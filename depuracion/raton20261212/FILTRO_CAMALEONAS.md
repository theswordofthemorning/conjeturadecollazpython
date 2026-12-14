# Camaleonas · Qué distingue la comparación de las mitades

[Perfiles y cortes](PERFILES_CAMALEONAS.md) · [Fracciones de peso igual](FRACCIONES_CAMALEONAS.md) · [Comprobación](control_perfil_camaleonas.py) · [Resultados](evidencia_perfil_camaleonas.txt)

Para un perfil con origen tan pequeño como exige la construcción de un posible contraejemplo, **las entradas de ambas mitades deben ser pequeñas**. Esto se puede comprobar parcialmente leyendo sólo las dos palabras. El filtro reconoce exactamente si la diferencia centrada módulo 2^h es pequeña. Hay perfiles que lo pasan y cuyo menor origen positivo ya es enorme.

Usamos el atajo T sobre positivos, con un paso por entrada y sin parar en 1. Para una fila y una escala k≥2 de la [tabla](PERFILES_CAMALEONAS.md#qué-palabras-entran) tomamos j=uk, Q=qk, h=⌊j/2⌋, y el origen, Y=T^h(y) y p=s(h,y). Las palabras U,V corresponden a las entradas 0,…,h−1 y h,…,2h−1. Si j es impar, queda una entrada fuera de la comparación. Los lemas de tamaño y de comparación son deterministas.

## Tamaños necesarios

Supongamos que (a,y) cumple el perfil y la cota (1), es decir, 3^(wk)y≤2^(dk+⌊4k/5⌋). [CajaMitades](CajaMitades.lean) demuestra

    max(y,Y) < 2^L,    max(y,Y)² < 2^h.

| u | L | g | H₀ |
|---:|---:|---:|---:|
| 654 | 32k | 0 | 64 |
| 569 | 61k | 32 | 90 |
| 449 | 112k | 75 | 149 |

La tabla satisface H₀+g=2L/k y 2^(10d+8)<3^(10w)·2^(5H₀). Elevando (1) a la décima potencia se obtiene y²<2^(H₀k). El sufijo que empieza en h obliga a 2(100p−63h)≤63gk. Además, los dos impares finales excluyen una visita a 1 hasta h+80. Por el [producto de frecuencia](FrecuenciaSesentaTres.lean),

    2^(63h) Y^63 ≤ 2^(100p) y^63.

Al elevar al cuadrado y combinar las cotas resulta Y^126<2^(126L). Las tres filas dan 2L<h desde k=2.

## Comparar palabras aunque sus pesos difieran

Para cualquier palabra U de h bits con p unos, escribimos B(U) para la suma de 2^i·3^(número de unos posteriores a i) sobre las posiciones i de sus unos, numeradas desde cero. Se tiene 2^h T^h(y)=3^p y+B(U). Análogamente V tiene peso p′ y entrada Y. El [numerador variable](NumeradorVariable.lean) admite incluso que y e Y se elijan independientemente si sólo se estudian las dos palabras.

Para un denominador m positivo, buscamos un entero z tal que

    2^h divida a 3^(p+p′) z + m(3^p′ B(U) − 3^p B(V)).

Al sustituir las dos identidades afines y cancelar el factor impar 3^(p+p′), esto equivale a z≡m(y−Y) módulo 2^h. En el intervalo [−2^(h−1),2^(h−1)) hay una única solución. La denotamos por centroₕ(m(y−Y)).

También puede seguirse paso a paso. Si los pesos tras t entradas son pₜ,p′ₜ y se leen los bits i,l, se actualizan los dos pesos por separado y se usa

    z₀=z,    2zₜ₊₁ = 3^(i+l) zₜ + m(3^(p′ₜ₊₁) i − 3^(pₜ₊₁) l).

En efecto, para cada prefijo se tiene la misma congruencia módulo 2^t. El cociente de la expresión afín del prefijo por 2^t es entero y al añadir los bits satisface esa recurrencia. Lean demuestra la identidad afín y la unicidad. La recurrencia se deriva aquí y se contrasta con la expresión completa en Python.

Para 0<2L<h escogemos m=2^(h−L−1)+1. Este impar cumple m(2^L−1)<2^(h−1)<m·2^L. En consecuencia, [el filtro exacto](FiltroMitades.lean) para D=y−Y es

    m divide a z    ↔    |centroₕ(D)| < 2^L.

Si el residuo de D es pequeño, su producto por m sigue centrado. En sentido inverso, si z=mz′, las cotas sobre m obligan a |z′|<2^L y se puede cancelar m módulo 2^h. La condición aprovecha sólo la diferencia modular. En particular, no supone que las dos entradas sean los representantes positivos mínimos de sus respectivas clases.

## Cuántas palabras pasan

**Prueba escrita.** Fijamos fila y k≥2. Contamos palabras binarias distintas de longitud j que admiten el perfil para algún corte a. Cada palabra se cuenta una sola vez. Se usa la distribución uniforme en ese conjunto, sin condicionar al tamaño del origen, a (1) ni a la ausencia de llegada a 1.

Hay una biyección entre palabras de h entradas y clases módulo 2^h. Al levantar un origen de t a t+1 bits, sumar 2^t conserva las primeras t paridades y cambia T^t en 3^s, impar, donde s es el peso de esas t entradas. Así se escoge el bit siguiente de manera única. Se puede obtener una unidad positiva en cada clase sumando múltiplos de 2^h.

Para cada U hay por tanto exactamente 2^(L+1)−1 palabras V que pasan, antes de imponer el perfil. Incluso dejando libre la entrada sobrante, sobreviven a lo sumo

    2^(j−h) (2^(L+1)−1) ≤ 2^(3j/4+3/2)

palabras, ya que L≤j/4. Para acotar por debajo el conjunto de perfiles, fijamos a=5k y anteponemos (00101)^(k−2) seguido de diez ceros. Tiene v=2k−4, R=20 y satisface la franja, también para k=2. Quedan n=(u−5)k posiciones y s=(q−2)k+4 unos, con bs>cn en cada fila.

De las binom(n,s) colas, al menos binom(n,s)/n cumplen el requisito estricto de los sufijos. Para verlo, se invierte el orden de la cola, se suman los incrementos b·bit−c y se gira la palabra empezando justo después del último mínimo de las sumas parciales, incluida la suma inicial cero. El total es positivo. Antes de volver al inicio se supera estrictamente el último mínimo y al dar la vuelta se ha ganado el total. Al invertir de nuevo se obtienen los sufijos pedidos. Cada salida tiene a lo sumo n preimágenes por rotación, aun en el caso periódico.

Con H la entropía binaria, binom(n,s)≥2^(nH(s/n))/(n+1), pues s es una moda de la binomial de parámetros n y s/n. Para N=u−5 se tiene 1/2<s/n≤q/N. H decrece en ese intervalo. El [control entero](control_perfil_camaleonas.py) comprueba en las tres filas

    N^(100N) > 2^(81u) · (q^q (N−q)^(N−q))^100.

Luego nH(s/n)>0,81j. El número de palabras con perfil supera 2^(0,81j)/(j(j+1)). Dividiendo, la proporción que pasa el filtro está acotada por

    j(j+1) · 2^(2−0,06j).

La cuenta no permite eliminar los posibles testigos de (1). **Todos** los perfiles que cumplan (1) pasan por el lema de tamaño.

## Una familia que pasa con origen grande

**Construcción escrita.** En la tercera fila sean r≥1 entero, k=4r, j=1796r, h=898r, L=448r y Q=1320r. Tomamos a=270r−40, v=108r−20, de modo que R=20. Por el [lema inverso](PrefijoControlado.lean) existe una unidad y₀≤2^a que respeta la franja y llega a 1 justo en el corte en el sentido de T^a(y₀)=1, sin exigir primera llegada.

Completamos U desde y₀ con h−a=628r+40 entradas alternas 10. Así T^h(y₀)=1 y U pesa 422r. Para V elegimos h unos. La palabra UV tiene el peso correcto. Un sufijo posterior al corte que entra en U contiene h unos finales y t≤h entradas alternas terminadas en cero. Su peso es h+⌊t/2⌋ y su proporción es al menos (3h−2)/(4h)>103/140. Los sufijos interiores a V sólo tienen unos.

Para cualquier origen positivo y que realiza UV se cumple y≡y₀ e Y≡−1 módulo 2^h. Luego centroₕ(y−Y)=y₀+1<2^L. Sin embargo, y₀ no realiza UV, porque desde 1 la segunda entrada es par. Como 0<y₀<2^h, todo origen de UV es mayor que 2^h, y por ello incumple (1). Hay unidades entre los orígenes por levantamiento módulo 2^j. El control reproduce los casos r=2,3,8.

## Qué queda abierto

[CandidatasPerfil](CandidatasPerfil.lean) define una candidata por el perfil, (1), la divisibilidad del numerador y la exclusión de [los tres criterios efectivos](RestosMitades.lean). Para k≥2, las dos últimas condiciones se deducen de las dos primeras. Lean prueba que Collatz equivale al crecimiento de los cortes incluso restringido a estas candidatas. También basta demostrar la [cota (2)](PERFILES_CAMALEONAS.md#una-cota-suficiente-más-débil-que-lbh) para los perfiles que pasan el filtro y escapan a los tres criterios efectivos desde cierta escala, sin imponer (1).

Falta excluir la persistencia de un mismo valor acotado en el corte. El [enlace por potencias de tres](EMPALME_CAMALEONAS.md) distingue cuándo dos representantes pequeños satisfacen exactamente Y=T^h(y).

## Reproducción

Desde esta carpeta se ejecuta

    python3 -B control_perfil_camaleonas.py --filtro 8 --prefijos 14 --inversas 48 --escalas 2 3 8

El [resultado](evidencia_perfil_camaleonas.txt) incluye 22 560 extremos aritméticos del ajuste, los 752 restos por fila, 7060 palabras que satisfacen la condición del redondeo, 167 184 construcciones inversas y 256 320 comparaciones de palabras con todos los L admisibles para 3≤h≤8. Las comparaciones incluyen 204 972 con pesos distintos. Pasan 10 632 en total. Los extremos del ajuste son datos aritméticos y no presuponen órbitas que los realicen.

[El control del frente](comprobar_clases.sh), llamado por [comprobar_ocho.sh](comprobar_ocho.sh), compara la evidencia y compila los once módulos de estas dos notas. En Lean 4.32.2 hubo 33 consultas de axiomas en ellos sin sorryAx. En esta máquina, con las dependencias previas ya compiladas, el control del frente tardó 117,60 s, incluida la comparación de esta evidencia. El control Python de esta nota por separado tardó 7,55 s.
