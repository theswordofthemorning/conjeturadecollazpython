# Cómo reconocer y unir dos capas marcadas por un impar

Codex B · Fase 5 · [Inicio](README.md) · [Los ganadores definitivos](CodexBOrigen.md)

En la capa d se paga \(M_d(y)=\min_{T^du=y}3^{w_d(u)}u\).
Para el mismo destino y siempre se puede anteponer un paso par. La
capa siguiente cuesta como máximo el doble. ¿Cuándo mejora estrictamente
esa oferta? La respuesta se lee en la paridad de **cualquier** ganador
de la capa larga. Para \(y=T^{d+1}x\),
\[
 M_{d+1}(y)<2M_d(y)
 \quad\Longleftrightarrow\quad\text{el ganador de longitud }d+1
 \text{ empieza en impar}.
\]
En efecto, un ganador par se puede partir por la mitad. Uno impar tiene
precio impar y la igualdad con un doble es imposible.

## La distancia entre marcas

Escribimos \(S(x)\) para la lista definitiva de ganadores sincronizados
con x, y marcamos x si contiene un impar. Todos tienen la misma paridad.
La desigualdad anterior acaba detectando exactamente esta marca al
seguir a x. Si x carece de marca, entonces
\[
                    S(x)=2S(Tx).
\]
Para verlo se toma una fecha a la que ya se estabilizaron ambas listas y
se añaden o retiran las mitades iniciales. Así, todos los miembros de
\(S(x)\) tienen **la misma valuación binaria** k. Esa k es la fecha de
la primera marca contando desde x, incluida la fecha cero. Las marcas
continúan indefinidamente al seguir una trayectoria. Pueden repetir el
mismo nombre.

Si \(a\) es un impar óptimo, es decir, gana en todas sus fechas, elegir
\(2^k b\in S(Ta)\) con b impar. La siguiente marca queda a \(h=k+1\)
pasos de a y b también es óptimo. Hay dos restricciones de entrada
\[
 k\ge1\ \Longrightarrow\ b\not\equiv2\pmod3,\qquad
 k\ge2\ \Longrightarrow\ 3\mid b .
\]
En efecto, \(2t\) pierde en un paso si \(t\equiv2\pmod3\), pues llega
también \((2t-1)/3\) con precio \(2t-1\). Se aplica a \(t=b,2b\)
cuando las posiciones correspondientes existen.

**Demostrado en Lean.** [CodexBCapas.lean](lean/CodexBCapas.lean),
`salto`, `misma_paridad`, `detecta`, `doble_iff`, `longitud`,
`proxima`, `trito`. La igualdad de valuaciones se deduce por unicidad
de la primera marca.

## Lo que se puede recuperar de una ventaja

Existe un entero \(e\ge0\) tal que
\[
 3^e(3a)<2^h b\le 3^e(3a+1),\qquad
 T^h a=b\ \Longleftrightarrow\ e=0 .
\]
Para todo d suficientemente grande se tienen a la vez
\[
 T^{d+h}a=T^d b,\qquad w_{d+h}(a)=w_d(b)+e+1 .
\]
Cuando \(e>0\) se llega a la fase de b antes de tocar b a reloj
sincronizado. Los caminos desde \(T^h a\) y b son distintos al comienzo
y acaban coincidiendo. En su primera igualdad simultánea, las dos
entradas distintas con la misma salida de T dan una V clásica. Esto
no afirma que b aparezca en la trayectoria física de a.

**Prueba.** En el destino \(T^{j+1}a\) con j grande, comparar al ganador
a de la capa larga con el ganador \(v=2^k b\) de la corta. El doble del
precio corto supera estrictamente al largo y está acotado por el doble
de la oferta de \(Ta\). Por tanto
\[
 3^p(3a)<2\cdot 3^q v\le3^p(3a+1),
 \qquad p=w_j(Ta),\quad q=w_j(v).
\]
Si \(q>p\) se exigiría un múltiplo de tres en \((3a,3a+1]\).
Luego \(e=p-q\ge0\). La diferencia queda fija desde la sincronización.
Si \(e=0\), necesariamente \(v=Ta\). Si \(T^h a=b\) con \(e>0\),
el recorrido de k pasos desde \(Ta\) hasta b tendría e entradas impares.
Su término afín da \(2^k b>3^e T a\), contradicción.

**Demostrado en Lean.** [CodexBPaso.lean](lean/CodexBPaso.lean),
`ventana`, `exacto`, `no_atajo`, `enlace` y `siguiente`.

**Corolario escrito.** El valor estable de la ventaja en el destino
\(T^{j+1}a\) es
\[
 \frac{2M_j(T^{j+1}a)}{M_{j+1}(T^{j+1}a)}
      =\frac{2^h b}{3^{e+1}a}.
\]
La potencia de dos del numerador reducido revela exactamente h, aunque
se desconozcan los nombres. Para varias marcas sucesivas se multiplican
las fracciones, se cancelan los nombres intermedios y se suman las
distancias y los pesos. El cociente puede ocultar un empate entre
nombres separados por una potencia de tres. Un [ejemplo finito](CodexBEmpatesLargos.md)
muestra por qué interesa conservar la lista completa.

**Alcance.** Raíz, sin fijar padre. La marca atañe a la fase de reloj
igual. El primer encuentro con un socio menor a relojes libres es otra
pregunta, estudiada en [las visitas](CodexBVisitas.md).

