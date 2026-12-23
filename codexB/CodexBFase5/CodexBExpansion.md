# R80 · Incluso a 44, cada grupo es infinito

Codex B · 22-12-2026 · [Número de grupos](CodexBSaltoDeComponentes.md) · [Efecto sobre las 39 plantillas](CodexBSupervivientes.md)

**Demostrado en Lean.** Al plazo 44 hay infinitos grupos. Dentro
de cada uno hay infinitos viajeros, incluso si sólo se permiten
encuentros donde **las dos fechas están entre 16 y 44**. El resultado
da cotas por distancia y por tamaño. No presupone el destino de
ningún viajero.

## El cruce con los cortes

Raíz → 6800 padres → todos sus índices. De cada viajero se guardan
29 puntos, desde la fecha 16 hasta la 44. Ninguno es múltiplo de
tres. En la fecha 16 los viajeros tienen imágenes distintas.

En [las 95 clases críticas](CodexBCortesCriticos.md) se puede olvidar
todo salvo los nueve tritos bajos del punto de llegada. Se descartan
así 17 residuos completos módulo 19683, más de lo estrictamente
necesario. Llamamos admisible a un positivo que no cae en ellos ni
es múltiplo de tres. Todo punto admisible y tiene testigo en W a
una fecha de 16 a 43. Por ello el mismo testigo registra también
\(T(y)\). [Prueba](cruces/CodexBExpansionLocal.lean), `sirve`.

Si z está registrado, toda preimagen admisible y de z queda
registrada por un viajero que se une al grupo en un solo enlace.
Preimágenes de puntos diferentes son disjuntas, incluso si hay un
ciclo. [Prueba](cruces/CodexBRedInterior44.lean), `inversa` y `amplia`.

## Una suma que crece aunque se quiten ramas

Las preimágenes posibles de z son \(2z\) y, sólo si
\(z\equiv2\bmod 3\), \((2z-1)/3\). Se usan dos tablas de enteros
F y H en función de nueve tritos. En el lado derecho de las
desigualdades se asigna cero a toda rama inexistente o inadmisible.
En el izquierdo se permite **cualquier** z no divisible por tres.

\[
\begin{aligned}
250&\le F(z)\le1000, & 13F(z)&\le 10\sum_{Ty=z}F(y),\\
1250&\le H(z)\le50000, &
1005H(z)&\le594H(2z)+1355H((2z-1)/3).
\end{aligned}
\]

Se comprueban 39366 residuos a **diez** tritos, porque la rama impar
divide por tres. [Tabla](cruces/CodexBTablaDeExpansion.lean) ·
[Certificado](cruces/CodexBCertificaExpansion.lean) ·
[Transporte](cruces/CodexBExpansionLocal.lean).
El [control independiente](control/CodexBExpansion.py) reconstruye las
tablas reduciendo cada peso a lo permitido por los de sus preimágenes,
y coteja la salida con la tabla en Lean.
[Recuento exacto](evidencia/CodexBExpansion.txt).

Para la segunda tabla \(G(z)=H(z)/z^{3/4}\) satisface

\[
\sum_{Ty=z,\ y\ \mathrm{admisible}}G(y)\ \ge\ (201/200)G(z).
\]

Basta elevar a la cuarta potencia para verificar
\(594/1000\le2^{-3/4}\) y \(1355/1000\le(3/2)^{3/4}\).
[Prueba](cruces/CodexBDosExpansiones.lean).

## Por distancia

Sea S un conjunto finito de viajeros de W. Su muestra de puntos
tiene entre \(|S|\) y \(29|S|\) elementos. La suma de F sobre
la muestra crece por un factor de al menos \(13/10\) cada vez que
se incorporan todos los vecinos. Si \(B_n(S)\) incluye todo lo que
está a distancia a lo sumo n, entonces

\[
 116\cdot10^n |B_n(S)|\ge13^n |S|.
\]

Además, el número de vecinos que están fuera de S es al menos
\(3|S|/1120\). Cada nuevo testigo aporta como máximo 28 puntos
que sirvan como preimágenes y cada punto aporta como máximo 1000.
La desigualdad da una salida de todo conjunto finito no vacío.
[Prueba](cruces/CodexBCrecimientoPorRadio.lean), `frontera`,
`entero` y `uno`.

## Por tamaño

Elíjase un viajero x, \(z=T^{16}x\) y \(N\ge z\). Se toman todos los
puntos registrados por su grupo de la red restringida hasta el valor
N inclusive. Las preimágenes admisibles que quedan fuera de la lista
aportan en conjunto al menos \(G(z)/200\) y cada una vale a lo sumo
\(50000/N^{3/4}\). Todas superan N porque quedan registradas en el
mismo grupo. Cada testigo w de esas preimágenes cumple

\[
 N<2^{43}w,\qquad w\le2^{44}N.
\]

Si Q cuenta los viajeros de ese grupo en esa franja, se obtiene

\[
 N^3\le(224000\,Q)^4 z^3.
\]

Así, para x fijo, la cuenta hasta un límite K suficientemente grande
es al menos una constante positiva dependiente de x por \(K^{3/4}\).
No se afirma que el exponente sea óptimo ni que la constante sirva
para estimar el tamaño de un ejemplo pequeño.
[Prueba](cruces/CodexBCrecimientoPorAltura.lean), `visita`,
`crece` y `cardinal_entero`.

Para repetir el control de las tablas desde esta carpeta,

```sh
python3 -IB control/CodexBExpansion.py
```
