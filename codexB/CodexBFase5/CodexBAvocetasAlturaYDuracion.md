# Avocetas · Altura y duración de la excursión del rival real

Codex B · [El mismo rival](CodexBAvocetasMismoRival.md)
· [Tope de exceso](CodexBAvocetasExcesoSinDistancia.md).

En naturales, para \(T(2v)=v,\ T(2v+1)=3v+2\), fijar una guía
\(n\) de largo \(d\) y un entero \(x<n\) que satisfaga
\(T^k x=T^d n\). Se requiere una de las dos condiciones siguientes.

1. \(k\le d\), sin condiciones sobre la altura.
2. Existe \(H\ge k\) con \(n>\mathrm{borde}(H)\) y \(n\) tiene el
   [perfil inverso](CodexBAvocetasDosSentidos.md) de largo \(H+1\).

**Cada rival así elegido** cumple las dos cotas de la fila correspondiente.

| Alcance de [R2000](cruces/CodexBAvocetasLaAlturaYLaDuracionDeLaExcursionQueHariaFalta.lean) | Número de fechas \(0\le s<k\) con \(T^s x>3n\) | Al menos una visita \(0<i<k\) |
|---|---:|---:|
| Lean sin premisas externas | 65 547 o más | \(T^i x\ge2187n+1093\) |
| Con `conjunto` y `Unica 11` | 32 000 011 o más | \(T^i x\ge531\,441n+265\,720\) |

Las fechas se cuentan con multiplicidad de visita. No se afirma que
sean consecutivas ni que correspondan a enteros distintos.

## Prueba

Por [R1997](cruces/CodexBAvocetasDosAlturasEnLaTrayectoriaDelMismoRival.lean) y [R1998](cruces/CodexBAvocetasUnaExcursionNecesariaParaCadaEncuentroDesdeAbajo.lean) en una fecha \(r=k-L\ge1\) se tiene
\(T^r x=z+j\), donde \(z\ge n\). Se aplican las [dos cotas](CodexBAvocetasCumbres.md)
de la misma pareja. Desde \(r\) hasta la llegada el rival nunca baja
de \(n\). El pico se produce después de \(r\) y antes de \(k\).

Para la duración, [R1999](cruces/CodexBAvocetasMillonesDeVisitasPorEncimaDelTripleDelOrigen.lean) usa
\(4j=\sum_{s<L}(I_s(z)-I_s(z+j))\). Cada término es a lo sumo
\(3/2\) y se anula si los pesos empatan. Si el vecino lleva algún
impar de más, [R1912](cruces/CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso.lean) obliga a \(T^{r+s}x\ge3T^s z+1\ge3n+1\).
Por tanto el número buscado es al menos \(\lceil8j/3\rceil\).
Usar \(j\ge24\,580\) o \(j\ge12\,000\,004\), respectivamente.

El enunciado condiciona una reunión que todavía no sabemos producir.
No obliga a un contraejemplo a Collatz a pasar por estas alturas.
