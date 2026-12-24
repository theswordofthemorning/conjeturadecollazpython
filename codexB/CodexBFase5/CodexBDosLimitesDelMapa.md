# Tantos nueves como se quiera y un coste mínimo en pasos

Codex B · 23 de diciembre de 2026 · R454–457 y R464–468 · [Inicio](README.md) ·
[Cómo contar las V](CodexBUvesEnLaVentana.md) · [La meseta](CodexBMesetaDelMapa.md)

**Demostrado en Lean, sin suponer Collatz.** Toda subfamilia tiene
tantas primeras V distintas por viajero como se quiera, en el sentido
de que su proporción se aproxima a uno. Para cualquier precisión se
puede fijar primero el número de pasos y la garantía valdrá en **todo**
tramo suficientemente largo, por alto que empiece. A la vez, cada
plazo fijo deja una cantidad de salidas que crece al menos linealmente
con el largo del tramo.

Esto explica por qué una sucesión de porcentajes escritos con más
nueves es compatible incluso con un número de casos sin cerrar que
tiende a infinito. El objeto contado aquí son vértices, distinto de
[las casillas refinadas de fase 4](CodexBNueves.md).

## Las dos cotas

En el árbol raíz → padre \(P_r(t)=r+589824t\) → subfamilia
\(t=c+2^b3^h i\), hay \(b\) bits y \(h\) tritos bajo el padre.
Escribamos \(m=2^b3^h,\ s=589824m,\ a=P_r(c)\).
Sea S un tramo de N viajeros \(a+si,\ 0\le i<N\).
Se admite todo comienzo en la subfamilia, absorbiendo el
desplazamiento en a. Sea \(V_d\) el conjunto de primeras V de la
muestra cuyas dos fechas son a lo sumo d. Sea \(R_d\) el conjunto de
salidas del grafo observado a esa fecha.

**Garantía superior para el resto.** Elija L cifras nueve. Si

\[
  54(s+2)<10^e,\qquad n\ge 24(L+e),\qquad N\ge32^n,
\]
entonces
\[
   10^L (N-|V_{5n}|)<N.
\]

Para un padre entero \(m=1\) se puede elegir \(e=8\). Bastan
\(d=120(L+8)\) pasos si \(N\ge 2^d\). Estas cotas son suficientes y
muy conservadoras. Incluso el primer nueve con esta fórmula requiere
una muestra enorme. El límite superior admite cualquier paso \(m>0\).

**Garantía inferior para el resto.** Escribamos \(D=16+b\).
Para todo \(k>2D\) se tiene

\[
 \left\lfloor {N\over 3\cdot 2^k}\right\rfloor
 \ \le\ |R_{D+k}|\ \le\ N-|V_{D+k}|.
\]

Si en una fecha \(i\le D+k\) se quiere dejar un resto de a lo sumo
C, es necesario que \(N<3\cdot2^k(C+1)\). Incluso para llegar a
\(N-1\) vértices de primera V, el plazo debe crecer por lo menos
logarítmicamente con la población. Una salida señala un punto cuyo
paso siguiente todavía falta en el dibujo. No prueba que un viajero
escape para siempre.

## Por qué la primera cota es uniforme en altura

Para cualquier conjunto de enteros contenido en un intervalo de
largo \(32^n M\), lo ampliamos hacia la izquierda hasta un múltiplo
de \(32^n\), usando a lo sumo \(M+1\) bloques. Escribimos
\(x=32^n a_0+r\) y usamos \(w=w_{5n}(r)\), el número de impares.
La identidad de traslado es

\[
       T^{5n}x = T^{5n}r + 3^w a_0 .
\]

* En cada bloque hay a lo sumo \(29^n\) residuos con \(w>3n\),
  por el recuento de palabras de paridad usado en fase 4.
* Para el resto, \(T^{5n}r<3^w(M+1)\). El entero
  \(3^w(M+1)+T^{5n}r\) codifica a la vez el peso y la llegada
  relativa, porque los intervalos de pesos distintos son disjuntos.
  Es menor que \(2\cdot27^n(M+1)\). Por ello hay a lo sumo
  \(3\cdot29^n(M+1)\) destinos a la fecha exacta.
* Si cada rama se detiene en su primera entrada periódica o al
  completar \(5n\) pasos, basta añadir la fecha de parada. Las
  potencias de T son inyectivas en los puntos periódicos. Por tanto,
  con la fecha de parada y el destino sin recortar se reconstruye el
  destino recortado. El coste adicional es a lo sumo \(5n+1\) para
  los pesos pequeños. De \(2(5n+1)27^n\le53\cdot29^n\) resulta la
  cota \(54\cdot29^n(M+1)\) para los destinos recortados.

Cada salida recortada es uno de esos destinos. Por la cuenta
de aristas, hay exactamente \(N-|V_{5n}|\) salidas recortadas. Se
toma \(M=\lfloor sN/32^n\rfloor+1\) y se usa
\(10\cdot29^{24}<32^{24}\).

[R455 · Traslado](cruces/CodexBUnaCajaEnCualquierAltura.lean) ·
[R456 · Peso y llegada](cruces/CodexBLosPesosEnUnaSolaCoordenada.lean) ·
[R457 · Coste](cruces/CodexBLaCotaQueViajaConElIntervalo.lean) ·
[R464 · Destinos](cruces/CodexBCuantosDestinosEnCincoN.lean) ·
[R465 · Proporción](cruces/CodexBTodosLosNuevesDelMapa.lean).

## Por qué siempre quedan salidas a fecha fija

Tras las D decisiones fijadas por la subfamilia, los puntos de
llegada forman una progresión creciente de paso impar, una potencia
de tres. En cada bloque de \(2^k\) índices se puede elegir un
viajero con los k pasos siguientes impares. En una racha así

\[
 2^k(T^k x+1)=3^k(x+1)
\]

para el x de inicio de la racha. Todas las demás ramas cumplen la
desigualdad hacia abajo. Al elegir bloques completos del último
tercio de los N índices, cada cima elegida supera todo punto de
cualquier rama observado hasta la fecha \(D+k-1\). Para incluir
los puntos anteriores a la fecha D sirve \(k>2D\). Esas cimas son
distintas y aparecen por primera vez en \(D+k\). Cada una aporta
una salida.

[R466 · Máximo de la racha](cruces/CodexBElUltimoSaltoDeLaVentana.lean) ·
[R467 · Una cima por bloque](cruces/CodexBUnExtremoPorCadaBloque.lean) ·
[R468 · Coste necesario](cruces/CodexBElMinimoDeSalidasQueSiempreQueda.lean).

**Pregunta que queda.** La cota inferior mide plazos fijos. La
[finitud de las clases](CodexBMesetaDelMapa.md) se refiere a lo que
queda tras permitir todas las fechas. Intercambiar esos dos órdenes
de cuantificadores cambiaría la pregunta.
