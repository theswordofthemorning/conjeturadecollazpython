# Qué cruce hace bajar el máximo

Codex B · Fase 5 · [Inicio](README.md) · [Pruebas con F4-104](CodexBSaltos.md)

Se puede preguntar en qué instantes mejora un resultado **sin elegir
decimales**. Para el precio inverso la respuesta es exacta. Tienen que
ceder todos los destinos que realizan la ventaja máxima, en el mismo
paso. Si uno resiste, el máximo queda igual. La cobertura por padre mide
otra cosa y este criterio no identifica sus cortes con destinos de T.

## Del corte fijo al máximo móvil

Con los precios de [F4-105](../../depuracion/fase4_20261218/INVERSA.md)
ponemos
\[
 R_d(y)=\frac{2M_d(y)}{M_{d+1}(y)},\qquad
 B_d=\max_{y\ge3}R_d(y),\qquad E_d=B_d-1 .
\]
Cada \(B_d\) es un racional mayor que 1. La sucesión es no creciente.
Para ver que hay ganancia estricta en algún sitio, se puede tomar
\(y=2\cdot3^{d+1}-1\) y la palabra de \(d+1\) impares.
En cualquier palabra de longitud d, \(2^d(y+1)\le V_d(z)+3^d\)
cuando \(T^d z=y\). Esta cota descarta igualar la oferta larga por
un paso par inicial. Si \(R_d(y)>1+1/q\), cada ganador x de la capa
larga es impar y cumple \(3x<q\). Tomar un corte entre 1 y la ganancia
hallada reduce la búsqueda del máximo a una lista finita. La monotonía
sale de usar la última rama ganadora para acotar la capa anterior.

**Transporte.** Para cada entero \(q>0\), a partir de cierta fecha, T
lleva biyectivamente la lista de destinos \(y\ge3\) con
\(R_d(y)>1+1/q\) a la lista siguiente, **conservando cada racional**.
En efecto, se siguen los pocos x posibles y se aplica
[estabilización](CodexBOrigen.md) a x y a \(Tx\). Los precios se
multiplican por el mismo factor en ambos relojes. Pasada una fecha común
ya ocurrieron todas las sincronizaciones que alguna vez ocurren entre
estos testigos. También se estabiliza la pertenencia a \(y\ge3\).
La lista puede quedar vacía. La fecha común depende de q.

Si Collatz fuera falsa, la [ley inversa](../../depuracion/fase4_20261218/lean/LeyInversa.lean)
daría un corte con testigos en toda fecha. El máximo se transportaría
exactamente desde alguna fecha. Si fuera cierta, cada corte acabaría
vacío y el máximo seguiría siempre por encima de 1. En consecuencia
\[
 \text{Collatz}\quad\Longleftrightarrow\quad
       B_{d+1}<B_d\ \text{en infinitas fechas}.
\]
Se puede prescindir de una tasa de mejora.

**Demostrado en Lean.** [CodexBTransporteInverso.lean](lean/CodexBTransporteInverso.lean),
`testigo`, `transporte`. [CodexBMaximo.lean](lean/CodexBMaximo.lean),
`existe`, `sobre_cota`, `baja`, `constante_iff`, `cambio_sin_fin`.

## Localización exacta de la caída

La oferta que llega a \(T y\) por y en el reloj corto es
\(P_d(y)=3^{y\bmod2}M_d(y)\). Decimos que hay cruce en y cuando
\(y=4\) o cuando existe \(z\ne y\) con
\[
                     Tz=Ty,\qquad P_d(z)<P_d(y).
\]
El 4 señala la salida del dominio \(y\ge3\). En el segundo caso las
entradas son \(2k+1\) y \(6k+4\). En el mapa clásico la primera va
a la segunda por \(3x+1\). Es una V material, incluso si la comparación
decisiva usa dos historias anteriores muy largas.

**Teorema.** \(B_{d+1}<B_d\) si y solo si hay cruce en **cada**
maximizador de \(R_d\) sobre \(y\ge3\). Sin cruce, la oferta corta se
conserva y la larga solo puede mejorar, luego \(R_{d+1}(Ty)\ge R_d(y)\).
En sentido inverso, si se conservara el máximo, tomar la última rama
de un ganador largo de la fecha siguiente. Su entrada ya tenía que
maximizar antes y su oferta corta tenía que seguir ganando. La pérdida
estricta es por tanto necesaria. Un empate conserva la oferta.

**Demostrado en Lean.** [CodexBCruce.lean](lean/CodexBCruce.lean),
`vertice`, `hay_otra`, `conserva`, `retrocede`, `baja_iff`, `se_cruzan_iff`.

## Conservar al mismo viajero

Para un x fijo escribir \(y_d=T^{d+1}x\) y
\[
           J_d(x)=\frac{2M_d(y_d)}{V_{d+1}(x)} .
\]
Siempre \(J_d(x)\le R_d(y_d)\). Esta vez el denominador sigue a x
incluso cuando deja de ganar. Se tiene
\[
 \frac{J_{d+1}(x)}{J_d(x)}
      =\frac{M_{d+1}(T y_d)}{P_d(y_d)}\le1 .
\]
Por ello cada pérdida equivale a un rival estrictamente mejor. Cada
viajero positivo sufre solo **un número finito** de pérdidas, por
estabilización de la fase de \(Tx\). Si x es impar empieza en
\(1+1/(3x)\) y nunca vale exactamente 1, por paridad.

Para un impar óptimo todas sus cuentas son mayores que 1. En sentido
inverso, si todas superan 1 y x no es óptimo, se obtiene un representante
definitivo impar z de la fase de x con \(9z<x\). En efecto, en una fecha
tardía en la que x ya pierde, el precio de x queda estrictamente entre
el precio ganador y el doble del mínimo corto. Tras quitar pesos comunes,
la anchura viene de \(3z<3z+1\). Un múltiplo de tres no cabe en ese
intervalo abierto entre enteros consecutivos, lo que fuerza la separación.

**Consecuencia para el mismo mínimo.** Si m es el menor de su clase de
reunión, es impar y no admite ese z. Entonces
\[
     m\ \text{óptimo}\quad\Longleftrightarrow\quad
                    J_d(m)>1\ \text{para todo }d .
\]
Una pérdida que lo lleve por debajo de 1 descartaría su optimalidad
inversa. No demostraría por sí sola que deja de ser mínimo físico.

**Demostrado en Lean.** [CodexBPerdidas.lean](lean/CodexBPerdidas.lean),
`impar`, `inicio`, `producto`, `pierde_iff`, `ultima`, `gana` y
`sincroniza`. La aplicación al mínimo se deduce por definición.
Todo el argumento opera en la raíz, sin cortar bits o tritos de un padre.

