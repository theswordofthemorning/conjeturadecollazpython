# Una cadena por viajero al coste mínimo

Codex B · 21 de diciembre de 2026 · [Pizarra](CodexBPizarra.md) · [Mínimo afín](CodexBMinimoAfin.md) · [Primer nivel ternario](CodexBPrimerTrito.md)

**Si el viajero concreto alcanza el mínimo de impares de su padre en
una fecha dada, hay exactamente un visitante menor que lo alcanza.**
Otros visitantes pueden igualar el mínimo de pares. Toda esa lista se
obtiene retrocediendo por entradas impares desde el visitante único.
Esto permite guardar un solo número para representar la lista.

## El 91 en la pizarra

En el mapa T se divide al par por dos y se envía al impar a
\((3x+1)/2\). Se sigue tras 1. Los tres recorridos al 91 quedan así.

\[
 31\longrightarrow47\longrightarrow71\longrightarrow107
 \longrightarrow161\longrightarrow242\longrightarrow121
 \longrightarrow182\longrightarrow91.
\]

| Viajero menor | Pasos T hasta 91 | Entradas impares | Entradas pares |
|---:|---:|---:|---:|
| 71 | 6 | 4 | 2 |
| 47 | 7 | 5 | 2 |
| 31 | 8 | 6 | 2 |

El 71 es el único que llega con cuatro impares. Para recuperar los
otros dos se usa \(71+1=72=3^2\cdot8\). Cada vez se divide por tres,
se multiplica por dos y se vuelve a restar uno. Se acaba en el 31
porque \(31+1\) ya no es divisible por tres. Los tres comparten el
tramo desde 71. En el reloj clásico los pasos de 31 a 47 y de 47 a 71
pasan por las V 94 y 142, respectivamente.

[Comprobación del ejemplo](cruces/CodexBCadenaAguda.lean) y
[exhaustividad por fecha](cruces/CodexBPadresCadena.lean).

## Qué se fija y qué se permite variar

Raíz → padre \(r\) entre los 6800 → viajero \(x=r+589824t\).
Fijar **una** fecha \(0\le j\le16\), y escribir \(w=w_j(x)\) para
la cantidad de entradas impares entre x y \(T^{j-1}x\). Un visitante
es un \(0<y<x\) que alcanza \(T^j x\) en d pasos, sin cota previa
para d, con \(p=w_d(y)\). La fecha cero pregunta por el propio x.

La tabla depende del padre y de j. Se escribe \(s=\nu_2(r+1)\).
En la última fila se aplica primero la excepción.

| r módulo 9 | Fechas | Pares de más c | Impares de más Δ | Tritos adicionales h |
|---:|---|---:|---:|---:|
| 1 | Todas | 2 | 4 | 2 |
| 3 | Desde 1 | 3 | 6 | 4 |
| 7 | 0 | 4 | 7 | 5 |
| 7 | Desde 1 | 3 | 6 | 4 |
| 6 | De 1 a s+1 | 5 | 9 | 7 |
| 6 | Desde s+2 | 2 | 4 | 2 |
| 0 | De 1 a s+1 | 4 | 7 | 5 |
| 0 | 51327 desde 15 o 125055 en 16 | 2 | 4 | 2 |
| 0 | Desde s+2 salvo la excepción | 3 | 6 | 4 |

Si \(3\mid r\) y \(j=0\), no hay visita menor. Toda preimagen de un
múltiplo de tres se obtiene duplicando. Para las demás filas las cotas
se alcanzan simultáneamente al elegir t en los restos indicados abajo.
Esto incluye t con cualquier número de bits prefijados.

**Demostrado en Lean.** Para todo visitante se cumplen las tres cotas
\[
 p\ge w+\Delta,\qquad d-p\ge j-w+c,\qquad d\ge j+c+\Delta.
\]
La igualdad en la primera implica las otras dos y fija un único z como
visitante. Si no hay tal z, tampoco hay igualdad en la segunda. Si lo
hay, la lista completa de quienes igualan la segunda es
\[
 y_q=2^q\frac{z+1}{3^q}-1,\qquad
 d_q=j+c+\Delta+q,\qquad 0\le q\le\nu_3(z+1).
\]
Cada \(y_{q+1}\) es impar y \(T(y_{q+1})=y_q\). Hay
\(1+\nu_3(z+1)\) visitantes en la lista. Al conceder más pares pueden
aparecer otras ramas.

**Atención al mínimo.** Las cotas c y Δ son las mejores al variar t
en el padre. Para un t fuera de los restos óptimos no se describe aquí
su siguiente precio. Tampoco se obliga a un posible mínimo de clase a
tener un visitante.

## Demostración

1. En el sitio \(T^j r\) se invierte hasta consumir exactamente
   \(w+2\) impares en \(j+c+2\) pasos. Sea u un origen así obtenido.
   El certificado sobre la lista original de padres da
   \(9u=2^{c+2}r+b\), con \(-15\le b\le63\) y u impar. El cálculo
   revisa todos los orígenes en el extremo final de cada tramo de c y
   la existencia de uno en el inicial. La visita se prolonga por los
   pasos comunes entre ambas fechas.
2. Al cambiar a \(x=r+589824t\) los orígenes son exactamente
   \(U=u+2^{18+c}t\). La desigualdad estricta para el tamaño de una
   trayectoria permite restar ese incremento sin salir de los naturales.
   La fórmula de b sigue siendo válida reemplazando r por x y u por U.
3. No puede haber un camino más corto con \(w+2\) impares. De haberlo,
   se añadirían divisiones al inicio duplicando el punto de partida.
   Resultaría un origen par. El mínimo de cuatro impares adicionales
   de [C03 y el precio](CodexBMinimoAfin.md) permite retirar entradas
   hasta conservar \(w+2\). Si el visitante empata en pares, **todo
   el prefijo retirado es impar**.
4. Retrocediendo i impares desde U se obtiene
   \(2^i(U+1)/3^i-1\) si \(3^i\mid U+1\). Este número es menor que
   x exactamente para \(i\ge h\), con \(h=\Delta-2\). Se usa la
   banda del paso 1 y \(x\ge27\). Al menos dos factores de tres
   son necesarios. Dos posibles U difieren en como máximo ocho
   unidades por la banda. Dos que sirvan al mismo x tendrían que
   diferir en un múltiplo de nueve. **Hay como máximo uno.**
5. Para descartar toda llegada con \(\Delta\) impares adicionales
   o menos y más de c pares adicionales se prolonga hasta 16.
   Desde 4096 basta la separación entre pendientes y la desigualdad
   del reloj par. Por debajo, el núcleo revisa los subárboles cortos
   y dos casos a fechas explícitas. Esto evita suponer que el visitante
   que ahorra impares ya ahorra pares.

[Controles](cruces/CodexBCotasCadena.lean) ·
[6800 padres](cruces/CodexBLotesCadena.lean) ·
[Extremos](cruces/CodexBDatosCadena.lean) ·
[Traslación y unicidad](cruces/CodexBAlzaCadena.lean) ·
[Orden](cruces/CodexBCuotaCadena.lean) ·
[Prefijo](cruces/CodexBPrefijoCadena.lean) ·
[Exceso de pares](cruces/CodexBExcesoPar.lean) ·
[Clasificación](cruces/CodexBOptimoCadena.lean) ·
[Teorema por viajero](cruces/CodexBPadresCadena.lean).

## Qué parte ya estaba identificada

[Adelanto impar](../../depuracion/zorro20261213/victus3_20261218/ADELANTO_IMPAR.md),
del 18 de diciembre, fijaba el mínimo de impares para 1 a 16, los
parámetros que lo alcanzan y testigos. Aquí se ha reconstruido desde
la lista de padres una prueba de **unicidad del testigo** y de la
clasificación de todos los empates en pares. En particular, los 181
pares de padre y fecha con dos restos de t se explican sin dar dos
testigos óptimos al mismo x. Por ejemplo, en el padre 10843 y fecha 16,
el resto 13 módulo 81 da el primer z igual a 5392895 y el resto 34 da
14092191.

**Recuento exacto.** El [control independiente](control/CodexBGruposPadres.py)
compara los 108800 pares de padre y fecha 1 a 16 y los 6800 primeros
niveles de [F4-76](../../depuracion/fase4_20261218/CIFRAS.md).
[Salida](evidencia/CodexBGruposPadres.txt). El recuento se separa de la
demostración para toda la progresión.

