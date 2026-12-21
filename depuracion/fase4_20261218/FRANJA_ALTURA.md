# Perdices y Leonas · Cuánto tarda en subir un camino sin repetición

[Regresos](REGRESOS.md) · [Longitud anterior](../zorro20261213/LONGITUD_PREFIJOS.md) · [Suma de períodos](../zorro20261213/SUMA_PERIODOS.md) · [Mínimos](GIRO_MINIMO.md)

Usar el atajo \(T(x)=x/2\) en el par, \(T(x)=(3x+1)/2\) en el
impar positivo, incluso al pasar por 1. Son pasos del atajo.
El peso \(w_i\) cuenta las paridades impares de los sitios 0 a \(i-1\).
Poner
\[
 p=\log_3 2,\quad g=\log_2 3-1,\quad
 A=-p\ln p-(1-p)\ln(1-p),\quad \beta=A/\ln 2.
\]

Para un tramo de \(n\) valores distintos menores que \(2^h\), o para
la unión de todos los puntos periódicos menores que \(2^h\) **cuyo
ciclo completo** está bajo ese techo, se obtiene
\[
 \boxed{\quad n\le
 \exp\big(Ah-C h^{1/3}+O(h^{1/6}\sqrt{\ln h})\big),\qquad
 C=3\left(\frac{\pi^2gA^2}{8}\right)^{1/3}
 \simeq 2{,}03666534.\quad}                                      \tag{1}
\]
La constante implícita es absoluta al crecer \(h\). El factor ganado
frente a \(2^{\beta h}\) acaba superando cualquier potencia fija de
\(h\). El resultado no limita del mismo modo visitas separadas por
salidas del techo. Para ellas queda [F4-52](REGRESOS.md). La prueba
de (1) es escrita, con el paso combinatorio finito en Lean.

## F4-245. Separar bajadas y palabras contenidas

Sea \(E\subset[1,2^h)\) finito. Conservar un conjunto de flechas
\(x\mapsto T x\) dentro de \(E\) que sea inyectivo y deje sin salida
a \(b\) puntos. Para un tramo se deja libre la última flecha, \(b=1\).
En la unión de ciclos se conservan todas, \(b=0\).
Definir \(V(H)=\#\{x\in E:x<2^H\}\), \(0\le H\le h\).

Fijar \(1\le d\le k\le H\). Entre los puntos contados en \(V(H)\)
separar los que en los primeros \(H\) sitios no tienen flecha o
caen bajo \(2^{H-k}\). Para cada fecha impedida hay a lo sumo
\(b+V(H-k)\) comienzos, por inyectividad hasta esa fecha. En la
fecha final \(H\) cobrar por separado \(V(H-d)\) llegadas bajas.
Por tanto
\[
 V(H)\le H(b+V(H-k))+V(H-d)+\sum_{t=0}^{k-1} A_t(h,H,k,d).       \tag{2}
\]
Los \(A_t\) acotan a los demás comienzos agrupados por longitud
binaria \(J=H-t\). Se cuentan palabras de longitud \(J\) tales que
\[
 t-k<(\log_2 3) w_i-i<h-H+t+1\quad(0\le i\le J),\qquad
 2^{H-d+t}<3^{w_J+t}.                                          \tag{3}
\]
Basta contar cada palabra una vez. Dos orígenes con \(J\) paridades
iguales son congruentes módulo \(2^J\) y los dos están bajo \(2^J\).

Para probar (3), \(2^{J-1}\le x<2^J\) y
\[
 \frac{3^{w_i}}{2^i}x\le T^i x<3^{w_i}2^{J-i}\quad(i\le J).
\]
La cota superior se obtiene por inducción desde \(x<2^i q\),
con \(q=2^{J-i}\), subiendo \(q\) a \(3q\) en el paso impar.
Usar \(2^{H-k}\le T^i x<2^h\) para las dos barreras. En particular
\(T^J x+1\le3^{w_J}\). En los \(t\) pasos restantes se tiene
\(2^t(T^H x+1)\le3^t(T^J x+1)\). La cota de llegada
\(T^H x\ge2^{H-d}\) da la última condición estricta.

En el ensayo con \(h=389\) el techo numérico ya bajaba por un
factor superior a tres frente a C176. Aquí \(h\) mide tamaño de
enteros, sin relación con el número de bits leídos en F4-241.

## F4-246. Certificación de la reducción

[FranjaPalabras](lean/FranjaPalabras.lean) prueba la inyección en las
palabras y las tres condiciones de (3). [FranjaVisitas](lean/FranjaVisitas.lean)
demuestra (2), incluido el cobro por primera salida.
[FranjaTramo](lean/FranjaTramo.lean) da las dos aplicaciones y una
regla para usar una tabla de cotas \(v(H)\). En cada fila basta
\(v(H)\ge 2^H-1\) o verificar (2) sustituyendo \(V\) por \(v\)
con una elección válida de \(k,d\). Los dos índices de dependencia
son menores. Se puede elegir una regla distinta en cada altura.

## F4-247. Dos cuentas enteras y ejemplos en el núcleo

El [primer programa](control/franjaA.py) propaga un polinomio en el
peso, multiplicando por \(1+X\) y cortando según las dos barreras.
Usa base \(2^{J+1}\), sin acarreo pues hay a lo sumo \(2^J\)
palabras. Reutiliza las filas con igual \(J,k-t\). Prueba
\(1\le k\le40,\ 1\le d\le8\) dentro de los índices legales en
las últimas 131 alturas. Las restantes tienen la cota trivial.
Se retienen sólo las dependencias de la fila final.

El [contraste](control/franjaB.py) retrocede desde los pesos finales
admisibles, sumando las dos continuaciones en enteros separados.
Reproduce las 2172 [filas empleadas](evidencia/capasFranja.csv) y
la [tabla de cotas](evidencia/franjas.csv), incluida la columna
anterior de C176 con \(q=\lfloor ph\rfloor\). Hasta \(h=12\)
también enumera exhaustivamente las palabras para toda combinación
legal de índices y sigue los recorridos desde cada origen bajo el
techo hasta salida o repetición.

\(h\) | Cota de C176 para un tramo dividida por la de (2), truncada
---:|---:
32 | 1,420
64 | 1,931
128 | 2,834
256 | 2,685
389 | 3,680
512 | 3,698
768 | 10,958
1024 | 13,691

En 32 y 64 también se reconstruyen las cuatro cotas numéricas
[en Lean](control/formalFranja.py). Para \(h=64\) se obtienen
474 000 708 270 917 974 para un tramo y 474 000 708 270 880 083
para la unión de ciclos. El núcleo evalúa las palabras y cada fila.
[Consultas de axiomas](evidencia/franjaAxiomas.txt). Las demás
cifras son recuentos externos. Reproducción desde esta carpeta con
`bash control/comprobarFranja.sh datos` y
`ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2 bash control/comprobarFranja.sh formal`.

## F4-248. Ahorro asintótico

La única ley de probabilidad que sigue es una herramienta para
contar palabras. Dar a los bits independientes probabilidad \(p\)
de uno. El incremento de \(S_i=(\log_2 3)w_i-i\) es \(g\) o
\(-1\), de media cero y varianza \(g\). Para cualquier intervalo
de ancho \(R\ge2\), la probabilidad de permanecer en él durante
\(J\) pasos, desde cualquier posición interior, es a lo sumo
\[
   C_0(R+2)\exp\left(-\frac{\pi^2 g J}{2(R+2)^2}\right).          \tag{4}
\]

**Prueba de (4).** Trasladar a \([0,R]\). Tomar
\[
 \theta=\pi/(R+2),\quad
 \eta=(1+g)^{-1}\ln\frac{(1-p)\sin\theta}{p\sin(g\theta)},\quad
 f(y)=e^{\eta y}\sin(\theta(y+1)).
\]
El seno es no negativo hasta una unidad fuera de ambos lados.
La elección de \(\eta\) cancela el término coseno al promediar
los dos saltos. Al eliminar las trayectorias que salen, la esperanza
de \(f\) después de un paso es a lo sumo \(\lambda f(y)\), con
\[
 \lambda=p e^{\eta g}\cos(g\theta)+(1-p)e^{-\eta}\cos\theta
 =\frac{\operatorname{sinc}((1+g)\theta)}
  {\operatorname{sinc}(g\theta)^{1-p}\operatorname{sinc}(\theta)^p}.
\]
Aquí \(\operatorname{sinc}(u)=\sin(u)/u\). En \(0<u<\pi\) es
creciente \(-\ln\operatorname{sinc}(u)-u^2/6\).
Para verlo, el signo de la derivada lo da
\(3(\sin u-u\cos u)-u^2\sin u\), que nace en cero y tiene derivada
\(u(\sin u-u\cos u)>0\). Luego
\[
 -\ln\lambda\ge
 \big((1+g)^2-(1-p)g^2-p\big)\theta^2/6=g\theta^2/2.
\]
Además \(\eta=O(\theta^2)\) por Taylor, así que el cociente entre
máximo y mínimo de \(f\) en \([0,R]\) es \(O(R+2)\). Iterar la
desigualdad de un paso demuestra (4).

**Aplicación a las capas.** Elegir ahora
\(s=\lceil h^{1/6}\sqrt{\ln h}\rceil\) y \(k=d=s\) siempre que
\(H\ge s\). Las elecciones finitas de F4-247 no restringen esta
prueba. Escribir \(D=h-H,\ a=\pi^2 g/2,\ \mu=p\ln(p/(1-p))\).
Cada palabra en (3) pesa \(\exp(-AJ+\mu S_J)\), al menos
\(\exp(-AH-\mu s)\). La franja tiene ancho \(D+s+1\) independiente
de \(t\). Sin usar siquiera la condición final, por (4)
\[
  \sum_t A_t\le C_0 s(D+s+3)
       \exp\left(A(h-D)+\mu s-\frac{a(h-D-s)}{(D+s+3)^2}\right).
\]
Al iterar (2), el coste de la capa a distancia \(D\) se multiplica
a lo sumo por \((h+1)^{D/s}\). Hay a lo sumo \(h+1\) capas.
El resto para \(H<s\) se paga con \(2^s\). Ese resto y todos los
términos de extremos \(Hb\), para \(b\le1\), están acotados en
conjunto por \(\exp(o(h))\). Para las palabras escribir
\(z=D+s+3,\ B=A-\ln(h+1)/s\). La pérdida en el exponente frente
a \(Ah\) es al menos
\[
 Bz+\frac{ah}{z^2}-O(s+\ln h)
 \ \ge\ 3(B^2ah/4)^{1/3}-O(s+\ln h).
\]
La última desigualdad minimiza en \(z>0\), con \(B>0\) para \(h\)
grande. Sustituir \(B\) por \(A\) cuesta
\(O(h^{1/3}\ln(h+1)/s)\). Se obtiene (1).

### Aplicación al mismo origen

Sea \(M_n=\max_{0\le i<n}T^i x\) en un tramo sin repetición.
Tomando el menor \(h\) con \(M_n<2^h\) e invirtiendo (1),
\[
  \ln M_n\ \ge\ \frac{\ln n}{\beta}
     +\left(\frac{C\ln 2}{A^{4/3}}-o(1)\right)(\ln n)^{1/3}.
\]
El coeficiente vale aproximadamente 2,464375. Para una órbita
inyectiva esto rige a todo plazo suficientemente grande. Por
[F4-52](REGRESOS.md) es finita la suma de los inversos de los sitios.
Así \(T^j x\le C_1 x\,3^{w_j}/2^j\) por el producto de las
correcciones \(1+1/(3T^i x)\) en los sitios impares. La misma cota
inferior para el logaritmo del máximo del precio \(3^{w_j}/2^j\)
pierde a lo sumo \(\ln(C_1 x)\).

Si un [mínimo de la criba](GIRO_MINIMO.md) quedara fijo, su camino
o repetiría un valor, quedando en un ciclo, o tendría que alcanzar
esos máximos. Llegar al ciclo de 1 acabaría produciendo rechazo por
peso. Sigue faltando excluir otros ciclos y las trayectorias que
efectivamente suben. El resultado no modifica por sí solo la cuenta
de cobertura de F4-241.
