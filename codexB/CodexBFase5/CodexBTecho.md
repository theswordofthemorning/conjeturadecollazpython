# Vicuñas · Abrir la carretera por altura

[Inicio](README.md) · [Las filas F](CodexBFilas.md) · [Una órbita por clase que escapa](CodexBRayo.md)

**Pregunta de Omar.** Si a cada escala vuelve a haber alguien en la
carretera, ¿cómo averiguar si se trata del mismo entero? Aquí se fija
un techo entero \(b\) sobre **los dos recorridos**. Al subirlo aparecen
nuevos nombres. Un nombre que salió de la lista nunca vuelve a ella.

Usamos el atajo \(T(x)=x/2\) si x es par, \(T(x)=(3x+1)/2\) si es impar,
incluso después de 1. Las fechas empiezan en 0. Todas las alturas se miden
en valores de T. La altura clásica antes de dividir un resultado impar
por dos es otra magnitud.

## Cómo se lee la lista

Desde cada \(1\le x\le b\) se busca su primera salida \(s>b\).
Si T repite un sitio sin salir queda confinado. Por cada salida distinta
guardamos **solo el menor origen positivo**. Es el líder de esa salida
y se dice que está activo. Basta seguir como máximo \(b+1\) pasos por
origen. El propio T permite continuar desde cualquier encuentro con fechas
independientes. Así, x está activo exactamente cuando sale del intervalo
y ningún menor encuentra a x mientras ambos recorridos se mantienen en él.
En efecto, dos salidas iguales tienen el mismo último punto interior,
el impar \((2s-1)/3\). El otro posible predecesor sería \(2s>b\).

Escribir \(\mathcal O=\{x>0:x\equiv1,3\bmod 6\}\) y
\(D=\{3k+1:k\ge0\}\). Solo un nombre de \(\mathcal O\) puede estar
activo. El par encuentra a su mitad. El impar de resto 2 módulo tres
recibe al menor \((2x-1)/3\) antes de salir. Todo x de \(\mathcal O\)
está activo a su ingreso, en \(b=x\). Al pasar de un techo alto a otro
más bajo todavía por encima de x, una salida se acorta. Una reunión
ya presente en el techo bajo seguiría en el alto.

**Demostrado en Lean.** [Primer exceso](lean/CodexBPrimerExceso.lean),
[algoritmo finito](lean/CodexBFinito.lean) y
[alternativa y reunión](lean/CodexBEnlaceFG.lean). La imposibilidad de
reunión para un activo figura también en
[`incompatible`](lean/CodexBRamasCaja.lean).

## Una sola retirada en cada altura 6k+2

Un nuevo entero \(s=b+1\) solo afecta a caminos antiguos que salían
exactamente por s. Eso requiere \(s\equiv2\bmod3\), pues el último paso
interior viene de un impar. Si s es impar, el nuevo extremo \(T(s)\)
queda fuera y ningún origen anterior salía directamente por él. El líder
se conserva. Si s es par, necesariamente \(s=2n\) con \(n=3k+1\).

En el techo \(2n-1\) ya se llega a \(2n\) desde \(4k+1\). Sea \(a\) el
líder de esa salida. Agregar \(2n\) prolonga la trayectoria hasta n.

* Si desde n se queda dentro o se regresa a \(2n\), a deja de estar activo.
* Si desde n se salía por otro sitio, sea c su líder. Se retira el
  mayor de a y c. El menor conserva la nueva salida común.

En ambos casos se quita exactamente un nombre. Lo llamamos \(G(n)\).
Como \(a\le4k+1,\ c\le n\), resulta \(3G(n)+1\le4n\).
Los dos orígenes pertenecen a la clase de n. Se obtiene un procedimiento
finito para G, aunque se desconozca si el propio n llega a 1.

| Techo nuevo | Lista respecto de la anterior |
|---|---|
| \(6k+1\) | Se añade \(6k+1\) |
| \(6k+2\) | Se retira \(G(3k+1)\) |
| \(6k+3\) | Se añade \(6k+3\) |
| \(6k+4,6k+5,6k+6\) | Se conserva |

Por tanto
\[
 |\mathcal A_b|=\left\lfloor\frac{b+5}{6}\right\rfloor+
                 \left\lfloor\frac{b+3}{6}\right\rfloor-
                 \left\lfloor\frac{b+4}{6}\right\rfloor.
\]
Así \(|\mathcal A_{6k}|=k\), sin hipótesis sobre Collatz.
El contador de pendientes crece incluso en un mundo donde cada nombre
individual termine saliendo. Es otro ejemplo del problema de intercambiar
los cuantificadores de [fase 5](../../fase5.md#las-tres-preguntas).

**Demostrado en Lean.** [Unicidad y existencia](lean/CodexBTechoFisico.lean),
[registro a cada altura](lean/CodexBSaldo.lean), [G](lean/CodexBFinito.lean).

## Dos obstáculos diferentes

Si \(x\in\mathcal O\), poner \(B_x=2n\) cuando \(G(n)=x\) y \(B_x=\infty\)
si no ocurre. Para \(b\ge x\), x está activo exactamente cuando \(b<B_x\).
El coste finito mínimo admite dos explicaciones. Puede haber un encuentro
con un menor dentro del techo o la órbita propia puede quedar confinada.
En particular, una retirada por sí sola no demuestra el descenso de x a
un socio menor.

* Falta x en G exactamente si x es el mínimo de su clase y su trayectoria
  escapa sin repetir. Esto equivale a permanecer activo en todos los techos
  desde su ingreso, o en cualquier sucesión no acotada de ellos.
* Una clase cíclica tiene exactamente una fila n donde la primera salida
  de n a techo \(2n-1\) vale \(2n\). En tal caso \(2n\) es el máximo de
  ese ciclo de T. La comprobación es finita.

Por ello Collatz equivale a que G cubra \(\mathcal O\) y la segunda
prueba solo dé positivo en \(n=1\).
[Persistencia](lean/CodexBPermanencia.lean) ·
[Detección del ciclo](lean/CodexBVuelta.lean), `criterio`.

## Tres zonas de precio

Para \(n=3k+1\), \(G(n)=4k+1\) si y solo si \(k\not\equiv1\bmod3\).
En el caso restante escribir \(n=9t+4\). Si \(t\equiv3\bmod4\),
\(G(n)=n\). Para los otros t se tiene \(G(n)\le8t+3\) con igualdad si
\(3\mid t\). En efecto, en la primera zona la primera subida impide
desalojar al impar antes de \(T(x)\). En la segunda intervienen
\(8t+3\to12t+5\to2n\) y el recorrido desde n. Si n cae enseguida,
sus primeros dos pasos bastan para la cota. Cuando \(3\mid t\), ninguna
entrada menor alcanza \(8t+3\), múltiplo de tres.

| Condición en \(x\in\mathcal O\) | Primer techo que lo retira |
|---|---|
| \(x\equiv1\bmod4\) | \(B_x=(3x+1)/2\) |
| \(x\equiv31\bmod36\) | \(B_x=2x\) |
| Restantes | \(B_x\ge(9x+5)/4\), incluyendo infinito |

[Escalas](lean/CodexBEscala.lean) · [Franjas](lean/CodexBFranjas.lean).

## La misma identidad en dos índices

La fila [F](CodexBFilas.md) usa el primer encuentro libre de x con un
menor. Si x es mínimo de una clase cíclica usa el empate al entrar
en el ciclo. La imagen de F coincide exactamente con la de G. Ambas son
inyectivas. Dado \(n\in D\), existe un único \(m\in D\) con
\(F(m)=G(n)=x\). Esta correspondencia es biyectiva y n, m, x son de la
misma clase. Además
\[
                         m\le4n .
\]
En el techo \(2n\) el encuentro que retira a x, si lo hay, ocurre después
o en su primera fecha libre. La entrada de x en esa primera fecha queda
por debajo o a la altura de \(2n\). Si está confinado, su recorrido entero
respeta el techo. La clave de una entrada t vale t o \(2t\), de donde
sale el cuatro.

**El cuatro se alcanza infinitas veces.** Para \(j\ge0\) tomar
\[
  n=61+3^{36}j,\quad x=81+4\cdot3^{35}j,\quad y=27+2^{56}j .
\]
Entonces \(0<y<x,\ T^{55}y=Tx=2n\). Al ser x múltiplo de tres la cita
no puede adelantarse a 0. Como \(x\equiv1\bmod4\), se tiene \(G(n)=x\)
y \(F(4n)=x\). Para x igual a 27 los índices son \(n=2308,\ m=46\).
El otro cociente supera 50 en ese mismo miembro \(t=0\) del padre 27.
[El ejemplo de 524287](CodexBLejos.md) y
[la extensión a cada padre](CodexBPadres.md) descartan cualquier cota
uniforme en esa dirección.

**Demostrado en Lean.** [Enlace](lean/CodexBEnlaceFG.lean),
[caso de igualdad y 27](lean/CodexBCuatro.lean).

## Recuento exacto independiente

[Control](control/CodexBTechos.py) por componentes sin orientación y
minimización de la altura máxima de ambos caminos, con repetición propia
admitida. Coinciden hasta 125252. Se contrastan también las salidas
literales para todo techo hasta 240. En 125252 hay 20875 nombres activos,
20876 retirados y una sola cima de ciclo detectada, la de 2.
[Ejemplos](evidencia/CodexBTechos.csv). La columna del encuentro al menor
techo puede indicar una fecha posterior a la del primer encuentro libre.

