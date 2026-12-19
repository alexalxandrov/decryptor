import random
import tempfile
import unittest
from pathlib import Path

import validate_results as vr


class ValidationDiagnosticsTests(unittest.TestCase):
    def test_common_ngram_score_is_deterministic(self):
        self.assertEqual(
            vr.common_ngram_score("THEQUICKBROWNFOX"),
            vr.common_ngram_score("THEQUICKBROWNFOX"),
        )

    def test_permutation_test_is_reproducible(self):
        a = vr.permutation_test("THEQUICKBROWNFOX", 40, random.Random(7))
        b = vr.permutation_test("THEQUICKBROWNFOX", 40, random.Random(7))
        self.assertEqual(a, b)
        self.assertGreaterEqual(a["permutation_p"], 1 / 41)

    def test_candidate_parser_extracts_metadata(self):
        content = """LP17 — РЕЗУЛЬТАТ ПОИСКА
Оценка эвристики: 61.25/100
Покрытие словарём: 82.0%
Распознано слов: 8
Цепочка преобразований: AUTO KEY VIG / period=120 / key=ᚠᚢᚦ

=== КАНДИДАТ (A-Z) ===
THEQUICKBROWNFOX

=== СЕГМЕНТАЦИЯ ===
THE QUICK BROWN FOX
"""
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "candidate.txt"
            path.write_text(content, encoding="utf-8")
            item = vr.read_candidate(path)
        self.assertIsNotNone(item)
        self.assertEqual(item["period"], 120)
        self.assertEqual(item["key"], "ᚠᚢᚦ")
        self.assertEqual(item["saved_score"], 61.25)
        self.assertEqual(item["text"], "THEQUICKBROWNFOX")

    def test_analyze_deduplicates_identical_plaintexts(self):
        content = """Оценка эвристики: 60/100
Цепочка преобразований: AUTO KEY VIG / period=120
=== КАНДИДАТ (A-Z) ===
THEQUICKBROWNFOX
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("a.txt", "b.txt"):
                (root / name).write_text(content, encoding="utf-8")
            report = vr.analyze(root.glob("*.txt"), 10, 3)
        self.assertEqual(report["input_files"], 2)
        self.assertEqual(report["unique_plaintexts"], 1)
        self.assertEqual(len(report["candidates"]), 1)
        self.assertTrue(report["candidates"][0]["long_key_warning"])


    def test_randomized_control_preserves_histogram_and_layout(self):
        import collections
        import start as lp
        import null_search as ns

        source = lp.PAGE17_DEFAULT
        randomized = ns.randomized_transcription(source, random.Random(17029))
        source_values, source_unknown = lp.parse_runes(source)
        control_values, control_unknown = lp.parse_runes(randomized)
        self.assertFalse(source_unknown)
        self.assertFalse(control_unknown)
        self.assertEqual(collections.Counter(source_values), collections.Counter(control_values))
        self.assertEqual(len(source), len(randomized))
        for before, after in zip(source, randomized):
            self.assertEqual(before in lp.RUNE_TO_INDEX, after in lp.RUNE_TO_INDEX)
            if before not in lp.RUNE_TO_INDEX:
                self.assertEqual(before, after)
        self.assertEqual(
            lp.transcription_group_lengths(source),
            lp.transcription_group_lengths(randomized),
        )

    def test_randomized_control_is_reproducible(self):
        import start as lp
        import null_search as ns

        a = ns.randomized_transcription(lp.PAGE17_DEFAULT, random.Random(17029))
        b = ns.randomized_transcription(lp.PAGE17_DEFAULT, random.Random(17029))
        self.assertEqual(a, b)

    def test_empirical_p_value_uses_plus_one_correction(self):
        import null_search as ns

        self.assertEqual(ns.empirical_p_value(90.0, [10.0, 20.0, 30.0]), 0.25)
        self.assertEqual(ns.empirical_p_value(10.0, [10.0, 20.0, 30.0]), 1.0)


    def test_resume_manifest_accepts_identical_configuration(self):
        import null_search as ns

        expected = {
            "source_sha256": "abc",
            "controls_requested": 20,
            "hours_per_run": 0.4,
        }
        ns.validate_resume_manifest(dict(expected), expected)

    def test_resume_manifest_rejects_changed_configuration(self):
        import null_search as ns

        with self.assertRaisesRegex(ValueError, "hours_per_run"):
            ns.validate_resume_manifest(
                {"source_sha256": "abc", "controls_requested": 20,
                 "hours_per_run": 0.25},
                {"source_sha256": "abc", "controls_requested": 20,
                 "hours_per_run": 0.4},
            )

    def test_archive_interrupted_trial_preserves_partial_logs(self):
        import null_search as ns

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            trial = root / "control_003"
            trial.mkdir()
            log = trial / "run.log"
            log.write_text("partial log", encoding="utf-8")

            archived = ns.archive_interrupted_trial(trial)

            self.assertIsNotNone(archived)
            self.assertFalse(trial.exists())
            self.assertEqual((archived / "run.log").read_text(encoding="utf-8"),
                             "partial log")

    def test_score_component_rebuild_matches_search_scorer(self):
        import validate_results as vr
        import start as lp

        text = "THEQUICKBROWNFOXJUMPSOVERTHELAZYDOG"
        expected, _segmented, _coverage, _words = lp.score_english(text)
        components = vr.score_components(text)
        self.assertAlmostEqual(expected, components["final_score_rebuilt"], places=4)


if __name__ == "__main__":
    unittest.main()
