# Ratón y Vicuñas · Cuánto cuesta reunirse antes del corte

[Fase 4](ESTADO.md) · [Reserva](RESERVA.md) · [Puerta](PUERTA.md) ·
[Salto](SALTO.md)

En las [6800 filas](evidencia/118.csv) se toman \(a=r+589824t_0\),
\(W=w_{16}(a),\,Y=T^{16}a\). El atajo \(T\) divide el par por 2 y
lleva el impar a \((3x+1)/2\). El peso cuenta entradas impares y
se sigue después de 1. Sea
\[
  H(x)=\min\{j\ge0:\exists\,0<y<x,\ D\ge0,\ T^D y=T^j x\}
\]
con mínimo infinito para el conjunto vacío. Para \(n\ge0\) fijamos
\[
   x=a+2^{16}3^{373}v,\quad v\ge0,\qquad 2^n\mid T^{16}x+1.
\]
La probabilidad es densidad natural relativa en esa progresión de
\(v\). El cálculo da, **para cada fila y cada \(n\)**,
\[
 \Pr(H(x)\le16+n)\ \le\ 489988974/10^{15}.
\]
También vale tras afinar la condición binaria a una subclase cualquiera.
A \(n=373\) más del 99,999951 % **de esa progresión** todavía espera
en 389. En el parámetro original se han fijado 371 cifras ternarias y
373 bits. La [cobertura F4-113](VECINO.md) se refiere a todos los
parámetros del padre con libertad en los dos relojes. Los denominadores
y la pregunta son diferentes.

## F4-133. Acotar el intervalo que hay que recorrer

Se parte de (3) a (6) de [Reserva](RESERVA.md). Es suficiente sumar
\(\lambda_L^{-2}\) por centro impar, donde
\[
 \lambda_L=2^L/(2^{16}3^{373}),\quad
 \kappa=2^{16}/3^W,\quad A=\kappa(Y+1).
\]
Se tiene \(L\ge608\), \(a\le z<\lambda_L A\),
\(w_L(z)=W+373+h\) y \(T^Lz\in I_h(Y)=[3^h(Y+1)-2^h,3^h(Y+1))\).
Se permite aquí todo \(h\ge0\) para que el cálculo sirva en todos
los \(n\).

Poner \(R=2^{28},\,P=2^{47}\). A cada sitio \(u\ge3\) se cobra
\(p(u)=\lceil P/u\rceil\) si es impar y menor que \(R\), cero en
otro caso. Una etiqueta entera no negativa \(s\) sirve si
\[
 s(Tu)\ge s(u)+p(u)\quad(u,Tu\ge3),\qquad
 s(b)\le S_a\quad(b\in I_h(Y),\ h\ge0).
\]
Dado que \(u_i=T^i z\ge a\) hasta el destino, la suma de \(1/u_i\)
en las entradas impares anteriores a \(L\) no supera \(S_a/P+L/R\).
La cantidad \(P_i=2^iu_i/3^{w_i(z)}\) sólo aumenta en los impares
y allí gana \(P_i/(3u_i)\). La banda implica
\(\lambda_L\kappa Y\le P_L<\lambda_L A\). Por ello
\[
  \lambda_L(A-C_L)\le z<\lambda_L A,\qquad
  C_L=\kappa+\frac A3(S_a/P+L/R).
\]
Hay a lo sumo \(\lambda_L C_L/2+1\) impares. Para \(L\ge d\)
la suma de costes está acotada por
\[
              C_{d+1}/\lambda_d+4/(3\lambda_d^2).               \tag{1}
\]
Se suman dos series geométricas usando que \(C_L\) es afín.
Equivalentemente, la diferencia de (1) en \(d\) y \(d+1\) es
\(C_d/(2\lambda_d)+1/\lambda_d^2\).

[PrecioPar](lean/PrecioPar.lean), [VentanaPar](lean/VentanaPar.lean),
[EtiquetasPar](lean/EtiquetasPar.lean), [ImparesPar](lean/ImparesPar.lean)
y [SeriePar](lean/SeriePar.lean) formalizan las desigualdades y la
suma finita de la cota bajo sus premisas. La etiqueta formal se
mide en unidades de \(1/P\).

## F4-134. Dos comprobaciones finitas

Se visitan todos los \(3\le u<R\). Desde cada uno se sigue hasta
el siguiente sitio bajo, conservando durante la excursión el precio
acumulado a la salida. [Un cálculo](control/precioReserva.cpp)
propaga mejoras y luego **comprueba cada arco**. [Otro](control/precioPorAltura.cpp)
ordena por tiempo de llegada a 1, de mayor a menor, y recalcula los
destinos desde \(a\). Cada sitio alto lleva el máximo sobre todas
las excursiones que pasan por él o cero si ninguna lo visita. Esto
da la desigualdad en los arcos de sitios altos, incluso si el sitio
no aparece en el cálculo. Todas las excursiones comprobadas quedan
por debajo de \(2^{62}\). Dos índices distintos cubren los extremos
de las bandas. Los [6800 límites](evidencia/precios28.csv) coinciden.

En cada fila se elige el primer \(d\ge608\) con (1) menor que
\(49/10^8\). Hay 1072, 5331, 396 y 1 filas con \(d=629,630,631,632\),
respectivamente. Para \(608\le L<d\) se corta la ventana también en
\(a\). [Fracciones](control/ventanasReserva.py) y
[productos cruzados](control/limitesReserva.py) coinciden en los
148926 intervalos y en los 148663 que quedan tras unir por longitud.

| Control en la unión | Cantidad |
|---|---:|
| Pares \((L,z)\) con \(z\) impar | 64137839698 |
| Delegados a enteros de precisión arbitraria en el primer recorrido | 372614 |
| \(T^L z>2\) | 20796 |
| Además \(w_L(z)\ge384\) | 431 |
| Coincidencias con filas antes de su corte | 75 |

[El primer recorrido](control/candidatosReserva.cpp) usa bloques
de 11 bits y comprueba el máximo 441 para llegar a 1 por debajo
de \(2^{24}\). Los pendientes se resuelven [paso a paso y por rachas](control/centrosReserva.py).
[El segundo](control/reservasPorGrupo.cpp) agrupa por las imágenes
de 16 pasos y continúa con bloques de 12. Coinciden los pares con
destino mayor que 2. Se contrastan la identificación por división
ternaria y el [cotejo directo contra los padres](control/repasarCentros.py).
Se admite sobreconteo si un candidato de la unión sirve a otra fila
fuera de su intervalo individual. [Detalle por longitud](evidencia/resumen.csv)
· [Coincidencias](evidencia/centros.csv).

## F4-135. Coste total

A cada fila se carga el coste de todas sus coincidencias, incluidas
las 27 que se pueden eliminar por [incompatibilidad](PUERTA.md).
Se redondean por exceso por separado la parte finita y (1) a unidades
de \(10^{-15}\). La mayor [suma](evidencia/cotas.csv) corresponde
a \(r=166911\). El paso de coste a densidad con reloj ilimitado es
el argumento escrito de [Reserva](RESERVA.md). Aquí se usa un solo
centro por par \((L,z)\) en una fila porque el peso determina \(h\).

Desde la carpeta de fase 4, `bash control/comprobarEspera.sh padres`
repite los dos recorridos, las cotas y las identidades. Requiere
varios GiB y recorre de nuevo la unión completa. Los censos son
externos a Lean. [Reproducción formal](RESERVA.md#verificación).
