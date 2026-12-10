# Tuple_Optional_Blank

## REQ_1

| Property | Value |
|----------|-------|
| pos      |       |
| type     | Req   |

### description
An optional tuple-typed field left blank must be treated as absent,
not as an invalid value, whether it arrives as a table row buffered
before "type" is seen (pos) or as a "###" heading after the record
is already open (vel).

### vel

