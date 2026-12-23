# R116–118 · Cuánto mapa puede imitar alguien que llega al 1

**Codex B · Fase 5 · 22 de diciembre. Demostrado en Lean.** Si un viajero
nunca llega al 1, todo su entorno ordenado hasta 11 enlaces de la red
de 45 aparece también alrededor de viajeros que sí llegan. Se preservan
a la vez todas las ramas, incluso las conexiones en la última capa.
El resultado depende de **qué permite ver el mapa**.

| Hipótesis sobre los enteros positivos menores que m | Fechas 0 a D de cada brazo | Radio R garantizado |
|---|---:|---:|
| [Laboratorio, m = 589824](../../depuracion/zorro20261213/BasesPadres.lean#L83) | 565 | 11 |
| [Verificación externa, m = 2^71](https://link.springer.com/article/10.1007/s11227-025-07337-0) | 57 104 163 801 | 1 268 981 416 |

La segunda fila es **condicional**. La premisa [Tramo](cruces/CodexBCartaEnUno.lean#L21)
figura en el enunciado. No se volvió a calcular en Lean el intervalo
de [Bařina](https://pcbarina.fit.vutbr.cz/). Los números de la tabla
son cotas suficientes. No identifican la primera capa capaz de separar.

## Qué lee la regla

Usamos \(T(x)=x/2\) en los pares y \((3x+1)/2\) en los impares.
\(p_i(x)\) cuenta los impares antes de la fecha i. Se continúa tras
llegar al 1. Llamamos clase de x a todos los enteros positivos cuyas
órbitas se encuentran con la de x en algún par de fechas.

* [Carta de fechas](cruces/CodexBCartaEntera.lean#L16). Todos los y
  con \(T^j y=T^i x\) hasta D por brazo. Cada cita registra
  \((i,j,y\bmod(2^j M),p_i(x),p_j(y))\). Se incluye el orden débil
  entre todos los nombres, que también permite saber si representan
  el mismo punto. Para cada \(M>0\) fijo vale el teorema.
* [Bola de la red](cruces/CodexBBolaDeLaCarta.lean#L18). Sólo los
  viajeros de los 6800 padres. Se unen cuando tienen una cita hasta
  45 por lado. Se conservan el centro, el orden, el padre, los pesos
  en cada fecha, las citas, los enlaces y los vectores de todas las
  rutas de longitud a lo sumo R al centro. [Pasar de carta a bola](cruces/CodexBBolaDeLaCarta.lean#L69)
  usa \(N=45(R+1)\) y \(M=589824\). El término adicional de 45
  cubre las aristas entre los vecinos de la frontera.
* Raíz → padre \(P_r(t)=r+589824t\) → subfamilia de índice
  \(t=t_0+2^N3^N k\). Son N bits y N tritos bajo el padre. Si x
  no llega al 1, hay [copias arbitrariamente altas](cruces/CodexBRedEnUno.lean#L27)
  en esa subfamilia, en la clase de **cualquier** entero positivo
  prefijado. Se pueden añadir congruencias finitas antes de elegir la copia.

Quedan fuera los valores absolutos, las distancias numéricas y las
consultas que aumentan el radio sin tope. Mirar adaptativamente
dentro de la misma bola no proporciona información adicional.
Una regla que identifique un contraejemplo atendiendo sólo a esos
datos y con ese radio se equivocaría también en alguien que llega al 1.

## R116 · Qué cambia al desplazar el centro

Para una cita \((i,j,y)\) escribe \(A=6^D\,2^{j-i}3^{p_i(x)-p_j(y)}\).
Es un entero positivo. Al mover x en \(6^D M n\), y se mueve en
\(A M n\). La [biyección por cita](cruces/CodexBBiyectaCita.lean)
conserva las fechas, los residuos y los pesos. El posible fallo al
juntar las biyecciones es el orden, que incluye los empates.

La [cota de los términos aditivos](cruces/CodexBOrdenDelMapa.lean#L40)
da \(-6^D2^D < 6^D y-Ax < 6^D3^D\). Por ello, desde
\(x\ge L_D=6^D(3^D+2^D)\), dos pendientes distintas ordenan los
puntos de la misma manera que sus valores. En pendientes iguales la
diferencia queda fija. [La carta se repite](cruces/CodexBCartaEntera.lean#L109)
por congruencia módulo \(6^D M\) desde ese umbral.

Incluso para x pequeño hay un [criterio exacto](cruces/CodexBCambioDeOrden.lean#L47).
Todas las traslaciones conservan la carta si y sólo si para toda
pareja \(y\le z\) se cumple \(A_y\le A_z\), contando también nombres
distintos del mismo punto. Una sola inversión descarta todas las
traslaciones suficientemente altas. Si el orden es compatible, la
[construcción de filas](cruces/CodexBCartaEnUno.lean#L33) produce
bloques de cualquier longitud en una misma progresión que repiten la
carta y alcanzan una misma órbita a fecha y peso comunes.

## R117 · Un intervalo verificado sirve para todos los mapas

Sean \(a\le b\) con \(T^s a=T^t b\). Se escribe \(p=p_s(a)\),
\(q=p_t(b)\) y \(\theta(s,p)=s\log2-p\log3\). Si la clase entera
tiene mínimo al menos m, entonces
\[
3m\,[\theta(s,p)-\theta(t,q)]\le p .
\]
En cada paso impar la corrección al logaritmo del producto es
\(\log(1+1/(3a_i))\le1/(3m)\). Se suman las correcciones del
primer brazo y se usa que las del segundo son no negativas.
[Prueba del coste](cruces/CodexBCosteDelUno.lean#L65).

Para comparar dos visitantes de x se prolonga la cita más temprana
hasta la más tardía. Entonces \(s,t\le2D\) y \(\min(s,t)\le D\).
La [brecha](cruces/CodexBBrechaDelMapa.lean#L11) exige que, en ese
rango, toda diferencia positiva tenga coste estrictamente mayor
que p. [Así se excluyen las inversiones](cruces/CodexBOrdenPorSuelo.lean#L44).

El certificado usa \(AQ-PB=1\) y
\(U=3m\theta(A,P)\), \(V=-3m\theta(B,Q)\). Basta comprobar
\(2D<A+B,\ U>D+P,\ V>\max(0,2D-B)\).
En efecto, se escribe \((s-t,p-q)=u(A,P)+v(B,Q)\).
Si el coste es positivo sólo es posible \(u\ge0,v\le0\).
Los dos de signo estricto igual quedan excluidos por \(2D<A+B\).
Para \(u\ge2\) basta \(2U>2D\). Para \(u=1\) se usa
\(p\le D+P\) y para \(u=0\), \(p\le2D-B\).
[Prueba en la base entera](cruces/CodexBBrechaDelMapa.lean#L79).

| m | (A,P) | (B,Q) |
|---|---|---|
| 589824 | (485,306) | (1054,665) |
| \(2^{71}\) | (10439860591,6586818670) | (103768467013,65470613321) |

[Logaritmos acotados con racionales](cruces/CodexBLogaritmosDelMapa.lean)
y [verificación de los dos certificados](cruces/CodexBDosUmbrales.lean).
La técnica de aproximación también aparece en las cotas de períodos
de ciclos. Aquí se aplica a dos ramas distintas y al orden de todos
los visitantes, sin suponer una vuelta.

## R118 · Consecuencia para la búsqueda

Si x escapa del 1, toda su clase queda fuera del intervalo verificado.
La brecha anterior le da el orden compatible. El levantamiento conserva
la carta y por tanto la bola. Si x ya llega al 1, él mismo sirve de
testigo. [Enunciados para las cartas](cruces/CodexBCartaEnUno.lean#L82)
y [para la red de 45](cruces/CodexBRedEnUno.lean#L43).

El [control racional de Doan](CodexBMurosDoan.md) motivó la pregunta.
Este argumento trabaja íntegramente dentro de los enteros positivos.
El paso siguiente consiste en [encontrar la inversión](CodexBInversiones.md)
que acaba con la posibilidad de copiar.
