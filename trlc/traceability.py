"""Build a generic traceability graph from parsed TRLC record objects."""

from dataclasses import dataclass, field
from collections.abc import Iterable
from typing import Any


@dataclass(frozen=True)
class TraceabilityNode:
    """Describe one TRLC record and its traceability relationships."""

    identifier: str
    type_name: str
    name: str
    values: dict[str, Any]
    upstream: tuple[str, ...] = ()
    downstream: tuple[str, ...] = ()


@dataclass
class TraceabilityGraph:
    """Index TRLC records and expose upstream/downstream links."""

    nodes: dict[str, TraceabilityNode] = field(default_factory=dict)

    @classmethod
    def from_records(cls, records: Iterable[Any]) -> "TraceabilityGraph":
        """Create a graph from resolved TRLC ``Record_Object`` instances."""
        values_by_id: dict[str, dict[str, Any]] = {}
        records_by_id: dict[str, Any] = {}
        for record in records:
            identifier = record.fully_qualified_name()
            records_by_id[identifier] = record
            values_by_id[identifier] = record.to_python_dict()

        upstream: dict[str, list[str]] = {
            identifier: _references(values)
            for identifier, values in values_by_id.items()
        }
        downstream: dict[str, list[str]] = {
            identifier: [] for identifier in records_by_id
        }
        for source, targets in upstream.items():
            for target in targets:
                if target in downstream:
                    downstream[target].append(source)

        return cls({
            identifier: TraceabilityNode(
                identifier=identifier,
                type_name=record.n_typ.name,
                name=record.name,
                values=values_by_id[identifier],
                upstream=tuple(upstream[identifier]),
                downstream=tuple(downstream[identifier]),
            )
            for identifier, record in records_by_id.items()
        })


def _references(values: dict[str, Any]) -> list[str]:
    """Extract fully-qualified record references from all field values."""
    references: list[str] = []
    for value in values.values():
        _collect_references(value, references)
    return references


def _collect_references(value: Any, references: list[str]) -> None:
    if isinstance(value, str):
        if "." in value:
            references.append(value.split("@", 1)[0])
    elif isinstance(value, dict):
        for item in value.values():
            _collect_references(item, references)
    elif isinstance(value, list):
        for item in value:
            _collect_references(item, references)
