# Ratón, Leonas, Cigarras y Vicuñas · Un origen izquierdo más temprano

16 de diciembre de 2026 · C88, B79 y A78 · [Regreso derecho](GIRO_Y.md) · [Red comprimida](RED_GIRO_Y.md) · [Evidencia](evidencia_giro_y.txt)

Se usan el mapa T positivo, los índices y las etiquetas S de [la ficha anterior](GIRO_Y.md). Para un giro de yₙ a yₘ sea E=ν₃(4m+1), t=E+6+c y s la hoja inicial. La siguiente tabla da el índice distinguido l de s y la ventaja en pasos de T del origen xₗ.

| c | l | s | Primer regreso de xₗ a un x | Ventaja δ |
|---:|---|---|---|---:|
| 0 | (9n+2)/2 | 3l | yₘ en E+5 pasos | 1 |
| 1 | 9n/8 | 6l+1 | yₘ en E+4 pasos | 3 |

## Adelanto exacto

Sustituir 27n+8=2^(E+4+c)v en s=2ᴱ⁺³v−1 da las dos expresiones de s. En ambos casos l es distinguido y l≢2 módulo 9, luego el código 2l es elegido. El reloj de s tiene d=E+1 y los regresos distinguidos tardan d+4 o d+3 según la forma de s. La [identidad de etiquetas](ETIQUETAS_REGRESO.md#antes-y-después-del-regreso) de xₗ, junto con la de yₙ, da

    S(H,yₙ) = S(H−δ,xₗ)    para H≥t.

[SustituirY](SustituirY.lean) prueba el adelanto. Para un apoyo perdido, la exigencia 2l≥w es precisamente w≤9n+2 o 4w≤9n. La única hoja inicial recupera las [dos cotas](INTERNOS_Y.md#las-dos-filas-interiores).

## Contacto antes del regreso

Hasta H<E+3 sólo aparece s. En la fecha E+3, las hojas del valor visitado son exactamente {s}∪S(54m+13). Como R lleva de yₘ a 54m+13, **desde E+3 hay una etiqueta común con el destino en fecha cero**. Es una garantía de contacto y no se necesita postular que antes los dos conjuntos sean disjuntos.

## Inclusión para todo plazo

Para todo H≥0 se cumple S(H,yₙ)⊆S(H,xₗ). Antes del contacto basta la hoja s, y tras el regreso basta el adelanto. Entre ambas fechas, para c=0 el lado izquierdo ya reúne s y todas las hojas de yₘ desde d+1. Para c=1 ocurre desde d+3. En este segundo caso sólo falta H=d+2=E+3, cuando ambos conjuntos contienen exactamente {s}∪S(54m+13).

[FechaGiroY.previa, contacto, puente y caben](FechaGiroY.lean) lo formalizan incluso para plazos cortos. Si l está admitido se pueden desviar hacia xₗ todas las incidencias de yₙ. Si queda fuera y m está admitido se usará un único enlace con una hoja del destino.
