# La vuelta de las V se divide en tramos de dos y cuatro

Codex B · 23 de diciembre de 2026 · R542–553 · [Inicio](README.md) ·
[El frente](CodexBFrenteTernario.md) · [Las V de una subfamilia](CodexBMapaUniversal.md)

**Demostrado en Lean.** El frente se actualiza sin recuperar los
números que se agruparon en él. Hay dos operaciones auxiliares sobre
cada punto. Una recorre cíclicamente el piso completo. La otra entra
en el piso siguiente, justo en las candidatas a V que tienen dos
predecesores ajenos a los múltiplos de tres.

El ciclo descrito aquí pertenece a la **regla de actualización del
mapa**. Volver a la misma posición con esa regla no implica volver
con T. Resolver la vuelta para T sigue siendo la parte pendiente.

## Cómo crece el mapa

Sea \(P=3^w\). El piso w consta de los enteros \(x\in[2P,3P)\)
no divisibles por tres. El primer piso de índice cero es \(\{2\}\).
Desde cada x se calculan \(T(x+2P)\) y \(T(x+3P)\). El conjunto
unión de esas dos imágenes, quitando duplicados, da exactamente
el frente de la siguiente fecha.

Uno de los dos argumentos es par y el otro impar. Escribimos E para
la salida del argumento par y O para la del impar. Se caracterizan por

\[
E(x)\in\text{piso }w,\quad 2E(x)\equiv x\pmod P,
\qquad
O(x)\in\text{piso }w+1,\quad 2O(x)\equiv3x+1\pmod{3P}.
\]

R544 usa que las potencias de 2 recorren todas las unidades módulo
\(3^w\). Para \(w\ge1\), E forma una sola vuelta de periodo mínimo
\(2\cdot3^{w-1}\). La salida O es inyectiva y su imagen es
exactamente el conjunto de y del piso siguiente que valen 2 u 8
módulo 9. El origen de una entrada y es
\(2P+(\lfloor2y/3\rfloor\bmod P)\).

## La conexión con las V de Omar

De la raíz se pasa a cualquiera de los 6800 padres y a cualquier
subfamilia a b bits y h tritos por debajo del padre. Las entradas O
están en el núcleo común de candidatas en todos esos mapas.
Por R482, una entrada representa una primera V verdadera si y sólo
si **su valor no es periódico bajo T**. También puede haber V del
borde de una subfamilia que dependan de sus viajeros iniciales.

Desde el piso 1 hacia arriba, una entrada y los giros E posteriores
hasta justo antes de la siguiente entrada forman uno de dos bloques.

| Origen x | Entrada O(x) módulo 9 | Restos en el bloque | Longitud |
| --- | ---: | --- | ---: |
| x vale 1 módulo 3 | 2 | 2, 1, 5, 7 | 4 |
| x vale 2 módulo 3 | 8 | 8, 4 | 2 |

En el primer salto desde 2 se obtiene el bloque especial 8, 7.
Cada posición del piso siguiente tiene **un único** origen y desfase
en estos bloques. Se recupera el desfase con la tabla. Para regresar
a la entrada se multiplica por dos ese número de veces en los
residuos del piso y se elige el representante del piso. Así quedan
cubiertas también las posiciones entre candidatas.

## Dirección compacta

Una posición del piso \(k+1\) se describe con \(0\le n<3^k\) y un bit
\(b\in\{0,1\}\). El índice n se escribe con k tritos incluyendo los
ceros iniciales. En el piso 1, b escoge entre 8 y 7. En los pisos
siguientes se separa el último trito \(t=n\bmod3\) y se usa la tabla.

| t | Bit que se pasa al piso anterior | Giros tras entrar desde aquel punto |
| ---: | ---: | ---: |
| 0 | 0 | b |
| 1 | 1 | b |
| 2 | 1 | \(2+b\) |

El resto de la dirección anterior es \(\lfloor n/3\rfloor\).
Esta receta da una biyección. El bit final vale 0 si el punto es 2
módulo tres y 1 si es 1 módulo tres. El recorrido que siempre
retrocede hasta la última entrada cuesta exactamente

\[
1+b+\sum_{i=0}^{k-1}2^{t_i}.
\]

Cada trito cuesta 1, 2 o 4 y los extremos alcanzables de este precio
son \(k+1\) y \(4k+2\). Esta es una fecha suficiente para que aparezca
el punto en el frente. La primera fecha real puede ser menor. R553
demuestra que 65 tiene precio 7 y entra por primera vez en fecha 6.
En la comprobación directa se alcanza desde 153.

## Verificación

**Recuento exacto.** El [control](control/CodexBFrenteTernario.py)
recorre todos los puntos hasta el piso 10, reconstruye las vueltas,
las entradas y los bloques y verifica las direcciones. En el piso 10
hay 39366 puntos, 13122 entradas, 6561 bloques de dos y 6561 de cuatro.
[Resultados](evidencia/CodexBFrenteTernario.txt).

- [R542, dos salidas](cruces/CodexBDosMandosParaElFrente.lean).
- [R543, ley modular](cruces/CodexBReglasDeLaVueltaYElAscenso.lean).
- [R544, una vuelta completa](cruces/CodexBUnaSolaVueltaPorPiso.lean).
- [R545, ascenso y V](cruces/CodexBCadaAscensoEsCandidatoAUve.lean).
- [R546, imagen e inversa](cruces/CodexBCadaCandidataTieneOrigenUnico.lean).
- [R547, tipos de bloque](cruces/CodexBDosOCuatroPosicionesPorEntrada.lean).
- [R548, cobertura sin solapamiento](cruces/CodexBElOrigenDeCadaPosicion.lean).
- [R549, precio de una ruta](cruces/CodexBElPrecioDeLaDireccionEnElFrente.lean).
- [R550, dirección por tritos](cruces/CodexBUnTritoPorPisoYUnBitFinal.lean).
- [R551, biyección](cruces/CodexBLaTablaCompletaDeDirecciones.lean).
- [R552, coste explícito](cruces/CodexBElCosteDeUnTritoEsUnoDosOCuatro.lean).
- [R553, un atajo comprobado](cruces/CodexBElPrecioYLaPrimeraFecha.lean).
