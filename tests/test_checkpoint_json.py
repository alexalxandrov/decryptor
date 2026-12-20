import json
import math
import tempfile
import unittest
from pathlib import Path

import start as lp


class StrictCheckpointJsonTests(unittest.TestCase):
    def test_save_checkpoint_emits_strict_json_and_restores_negative_infinity(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "checkpoint.json"
            lp._save_checkpoint(
                path,
                {
                    "stage": "keysearch",
                    "current_period_best_score": float("-inf"),
                    "diagnostic": {"positive": float("inf"), "not_a_number": float("nan")},
                },
            )

            raw = path.read_text(encoding="utf-8")
            self.assertNotIn("Infinity", raw)
            self.assertNotIn("NaN", raw)

            # The standard-library parser rejects NaN/Infinity when configured strictly.
            parsed = json.loads(
                raw,
                parse_constant=lambda value: (_ for _ in ()).throw(
                    ValueError(f"non-standard JSON constant: {value}")
                ),
            )
            self.assertIsNone(parsed["current_period_best_score"])
            self.assertIsNone(parsed["diagnostic"]["positive"])
            self.assertIsNone(parsed["diagnostic"]["not_a_number"])

            restored = lp._load_checkpoint(path)
            self.assertIsNotNone(restored)
            self.assertTrue(math.isinf(restored["current_period_best_score"]))
            self.assertLess(restored["current_period_best_score"], 0)
            self.assertIsNone(restored["diagnostic"]["positive"])
            self.assertIsNone(restored["diagnostic"]["not_a_number"])


if __name__ == "__main__":
    unittest.main()
