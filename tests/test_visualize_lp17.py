import unittest
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from visualize_lp17 import (
    build_payload,
    levenshtein_similarity,
    letters_only,
    window_ngram_profile,
    render,
)


class VisualizeLP17Tests(unittest.TestCase):
    def test_letters_only(self):
        self.assertEqual(letters_only("The 123, quick!"), "THEQUICK")

    def test_levenshtein_similarity(self):
        self.assertEqual(levenshtein_similarity("ABC", "ABC"), 1.0)
        self.assertEqual(levenshtein_similarity("A", "B"), 0.0)
        self.assertGreater(levenshtein_similarity("THEMESSAGE", "THEMESSAGF"), 0.8)

    def test_window_profile_covers_end_of_text(self):
        profile = window_ngram_profile("THE" * 40, window=48, step=12)
        self.assertTrue(profile)
        self.assertEqual(profile[0]["start"], 0)
        self.assertEqual(profile[-1]["end"], 120)
        self.assertTrue(all(0 <= x["bigram"] <= 100 for x in profile))
        self.assertTrue(all(0 <= x["trigram"] <= 100 for x in profile))

    def test_render_creates_self_contained_dashboard_and_valid_javascript(self):
        payload = build_payload({
            "source_commit": "abc123",
            "candidates": [
                {"file": "a.txt", "plaintext": "THEQUICKBROWNFOX", "period": 12,
                 "method": "VIG", "quadgram_score": 80, "recomputed_score_external_quadgram": 70,
                 "saved_coverage_pct": 90, "recomputed_dictionary_coverage_pct": 50,
                 "segmentation": "THE QUICK"},
                {"file": "b.txt", "plaintext": "THEQUICKBROWNFOX", "period": 12,
                 "method": "VIG", "quadgram_score": 79, "recomputed_score_external_quadgram": 69,
                 "saved_coverage_pct": 89, "recomputed_dictionary_coverage_pct": 49,
                 "segmentation": "THE QUICK"},
            ],
        })
        page = render(payload)
        self.assertIn("LP17 — визуальная диагностика", page)
        self.assertIn('id="payload"', page)
        self.assertIn('id="matrix"', page)
        self.assertNotIn('src="http', page)
        if shutil.which("node"):
            static_path = Path(__file__).resolve().parents[1] / "lp17_visual_report.html"
            pages = [page]
            if static_path.is_file():
                pages.append(static_path.read_text(encoding="utf-8"))
            with tempfile.TemporaryDirectory() as tmp:
                for index, html_page in enumerate(pages):
                    scripts = re.findall(r"<script>([\s\S]*?)</script>", html_page)
                    self.assertEqual(len(scripts), 1)
                    js = Path(tmp) / f"dashboard_{index}.js"
                    js.write_text(scripts[0], encoding="utf-8")
                    result = subprocess.run(["node", "--check", str(js)],
                                            capture_output=True, text=True)
                    self.assertEqual(result.returncode, 0, result.stderr + result.stdout)

    def test_payload_builds_similarity_and_near_duplicate_groups(self):
        report = {
            "source_commit": "abc123",
            "candidates": [
                {
                    "file": "results/a.txt", "plaintext": "THEQUICKBROWNFOX",
                    "period": 12, "method": "VIG", "quadgram_score": 80,
                    "recomputed_score_external_quadgram": 70,
                    "saved_coverage_pct": 90, "recomputed_dictionary_coverage_pct": 50,
                    "segmentation": "THE QUICK",
                },
                {
                    "file": "results/b.txt", "plaintext": "THEQUICKBROWNFOX",
                    "period": 12, "method": "BEAUFORT", "quadgram_score": 79,
                    "recomputed_score_external_quadgram": 69,
                    "saved_coverage_pct": 89, "recomputed_dictionary_coverage_pct": 49,
                    "segmentation": "THE QUICK",
                },
                {
                    "file": "results/c.txt", "plaintext": "ZXQVMKJHGFDSAPOI",
                    "period": 16, "method": "VARIANT", "quadgram_score": 40,
                    "recomputed_score_external_quadgram": 39,
                    "saved_coverage_pct": 10, "recomputed_dictionary_coverage_pct": 9,
                    "segmentation": "[ZXQ]",
                },
            ],
        }
        payload = build_payload(report, threshold=0.90)
        self.assertEqual(payload["count"], 3)
        self.assertEqual(len(payload["similarity"]), 3)
        self.assertEqual(payload["similarity"][0][1], 1.0)
        self.assertIn(["C01", "C02"], payload["near_duplicate_groups"])
        self.assertEqual(payload["candidates"][0]["length"], 16)


if __name__ == "__main__":
    unittest.main()
