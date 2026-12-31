"""Tests for the generic TRLC traceability graph."""

import unittest

from trlc.traceability import TraceabilityGraph


class TraceabilityGraphTest(unittest.TestCase):
    def test_builds_bidirectional_links(self):
        class Record:
            def __init__(self, name, references):
                self.name = name
                self.n_typ = type("RecordType", (), {"name": "Requirement"})()
                self._references = references

            def fully_qualified_name(self):
                return f"pkg.{self.name}"

            def to_python_dict(self):
                return {"traces": self._references}

        graph = TraceabilityGraph.from_records([
            Record("child", ["pkg.parent@1"]),
            Record("parent", []),
        ])

        self.assertEqual(graph.nodes["pkg.child"].upstream, ("pkg.parent",))
        self.assertEqual(graph.nodes["pkg.parent"].downstream, ("pkg.child",))


if __name__ == "__main__":
    unittest.main()
