# Cuántas subidas quedan fuera de las rachas elegidas

F4-203 a F4-205. Prueba escrita con certificado parcial de las
constantes en Lean. Combina el corte por [peso y destino](PESO.md),
la [desigualdad para intervalos disjuntos](RACHAS_MIXTAS.md#f4-201-rachas-de-exponente-constante-en-un-camino-abierto)
y un recuento publicado por Mike Winkler. La elección de preguntar
por esos orígenes se debe a Omar.

Se usan \(T,U,L=\log_2 3,g=L-1\) como en
[Rachas mixtas](RACHAS_MIXTAS.md). En el reloj de \(T\) ponemos
\(b_j=T^j(x)\bmod 2,\ w_j=\sum_{i<j}b_i,\ u_j=j-Lw_j\).
El reloj de \(U\) cuenta impares. Una **subida** es un paso de \(U\)
de valoración uno, es decir, una pareja \(11\) de \(T\). Ser impar
y dar una subida son sucesos distintos.

## Dos trabajos de Winkler y las preguntas del laboratorio

* [Mike Winkler, desviaciones moderadas, teorema 1](https://doi.org/10.5281/zenodo.25106985).
  El manuscrito está fechado el 10 de diciembre de 2026 y la ficha
  de Zenodo el 11. Se cuenta \(w_j/j\) hasta la primera llegada a 1.
  Su punto de referencia es \(1/2\). La cuenta de
  [F4-186 a F4-190](VISITAS_CRITICAS.md) es sobre el número de
  parejas \(11\) frente a \((2-L)w_j\), para primeras visitas a
  destinos impares. Aquí se utiliza directamente la cota de Winkler
  para obtener una población de comparación.
* [Mike Winkler, perfiles de antecesores, teoremas 1 a 3](https://doi.org/10.5281/zenodo.25106747),
  11 de diciembre de 2026. Toma impares en \((\lambda X,X]\) con
  \(0<\lambda<1\), primeras visitas a impares \(t\in[A,2A)\),
  \(3\nmid t\), y promedia el cuadrado de \(tN_t/X\) con divisor \(A\).
  En ventanas fijas del reloj normalizado, de interior no vacío y
  acotadas por arriba, obtiene orden \(\sqrt{\log R}\) para
  \(R=X/A\le A^\gamma\), \(0<\gamma<\log(4/3)/\log 3\),
  cuando \(A,R\to\infty\). Al mover el plazo cambia el orden.
  [F4-184](PESO.md#f4-184-el-segundo-momento) fija \(j\) pasos de
  \(T\), suma por peso y destino con factor \(3^{w_j}\) y admite
  cualquier subconjunto de un intervalo de \(2^j\) enteros.
  No exige primera llegada. El teorema de perfiles es un antecedente
  afín a la pregunta. La prueba siguiente usa F4-185 para trasladar
  excepciones y no requiere una ley límite para ese segundo momento.

## F4-203. Un corte anterior a todo destino pequeño

Sea \(m=\lceil\log_2 X\rceil\). Fijar \(r\ge1\). Salvo
\(O_r(X^{\,1-21/2000000})\) inicios impares \(1<x\le X\), existe
un corte \(b\) en un impar con las siguientes propiedades simultáneas,
para \(X\) suficientemente grande.

1. Hasta \(b\), inclusive, no se visita ningún valor menor que
   \(2^{0{,}007m}\). Además \(\log_2(T^b x+1)\le0{,}01m+O(1)\).
2. Se han completado al menos \(1{,}115m\) subidas.
3. En ese prefijo, **cualquier** selección de hasta \(r\) intervalos
   disjuntos de exponentes constantes de \(U\) ocupa en conjunto
   a lo sumo \(26m/50000\) pasos de \(T\).

La selección puede hacerse después de ver el futuro. El corte no
presupone que la órbita llegue a 1.

### Los sucesos que se excluyen

En una ventana de \(\ell\le m\) bits de paridad equiprobables, exigir
para todo \(q\le\ell\)
\[
 \left|w_q-\tfrac q2\right|\le\frac{\sqrt{qm}}{512},\qquad
 V_q\ge\frac{q-1}{4}-\frac{1{,}415}{512}\sqrt{qm},                \tag{1}
\]
donde \(V_q\) cuenta las parejas \(11\) completamente interiores a los
\(q\) bits. Para \(q=0\) ambas valen. En la segunda cuenta separar
parejas que empiezan en índice par e impar. Dentro de cada grupo son
independientes, con media \(1/4\). Si los tamaños son \(q_0,q_1\),
la suma de las raíces es a lo sumo \(\sqrt{2q}\).
Para cada grupo no vacío de tamaño \(h\), y para el peso, usar
la cota de cola para una suma de \(h\) Bernoulli independientes
centradas a distancia \(\sqrt{hm}/512\). En cada lado vale
\(\exp(-2m/512^2)\). Para verlo, la segunda derivada del logaritmo
de la función generadora exponencial centrada de una Bernoulli es
la varianza de una Bernoulli inclinada, a lo sumo \(1/4\).
Integrar dos veces, multiplicar las \(h\) cotas y minimizar el
exponente en la desigualdad de Markov. No se usa independencia
entre los dos grupos. El coste de (1) es
\(O((m+1)2^{-d m})\), con
\[
 d=\frac{2}{512^2\log 2}>0{,}0000109.
\]
Aquí \(\log\) es natural. Por ejemplo \(\log 2<0{,}694\) se verifica
con la suma de los primeros seis términos de \(\exp(0{,}694)\).

Excluir también las palabras con hasta \(r\) subintervalos disjuntos
de longitud total \(\ge m/50000\) en los que cada parte sea un
fragmento de \((1\,0^{e-1})^\infty\), con fase y \(e\ge1\)
arbitrarios por parte. Si \(e>m\) hay a lo sumo un 1 por parte.
Para \(e\le m\) bastan \(e\) y la fase. Incluyendo los extremos hay
a lo sumo \(O_r((m+1)^{4r})\) elecciones y cada una cuesta a lo
sumo \(2^{-m/50000}\). Esto incluye una sola racha de ceros.

Para cada fecha \(t\le6m\) que es máximo de \(u\) hasta entonces,
con \(u_t\le m\), exigir ambos controles en la ventana que comienza
allí y tiene \(\ell=\lfloor m-u_t\rfloor\) bits. Aplicar
[F4-185](PESO.md#f4-185-un-corte-con-control-punto-a-punto)
por cada pareja de fecha y peso, partiendo de \([1,2^m]\).
Las leyes binarias se usaron en intervalos completos de \(2^\ell\)
inicios. Solo se pierde un polinomio en \(m\) de grado dependiente
de \(r\). Descartar también \(x<2^{(1-1/50000)m}\). Como
\(21/2000000=0{,}0000105\), todos estos descartes juntos satisfacen
el exponente anunciado.

### Alcanzar el corte

Empezar en \(t=0\). Poner \(s=m-u_t\) y, mientras \(s>m/100\),
elegir \(q\in[0,\lfloor s\rfloor]\) donde \(u_{t+q}-u_t\)
sea máximo. Es otro récord. Denotar el incremento por \(u\),
la longitud de la ventana por \(\ell\) y \(z=\sqrt{ms}\).
Con \(1{,}5849<L<1{,}585\), (1) da
\[
 0{,}2075\ell-1{,}585z/512\le u
      \le 0{,}20755 q+1{,}585z/512 .
\]
La cota inferior usa la ventana entera y la superior los \(q\) bits.
Las cotas de \(L\) se comprueban por \(2^{15849}<3^{10000}\)
y \(3^{200}<2^{317}\). Como \(z\le10s\), para \(m\ge100000\)
se obtiene
\[
 0{,}175s\le u\le0{,}24s,\qquad
 V_q\ge \tfrac65 u-0{,}0065z-1/4 .                               \tag{2}
\]
Ver [ventana y raiz](lean/MargenDeRachas.lean).

Actualizar \(t\) a \(t+q\). El nuevo \(s\) está entre \(0{,}76s\)
y \(0{,}825s\), y el nuevo \(z\) es a lo sumo \(0{,}91z\).
Se necesitan a lo sumo 24 ventanas y
\(\sum q\le\sum s\le m/(1-0{,}825)<6m\). No se sale del dominio
controlado. Al parar, \(0{,}0076m\le s\le0{,}01m\).
Sumar (2) y usar \(\sum z\le m/(1-0{,}91)\) da
\[
   \sum V_q\ge \tfrac65\cdot0{,}99m-\tfrac{0{,}0065}{0{,}09}m-6
                       \ \ge\ 1{,}115m .
\]
Estos pares interiores son disjuntos como listas de posiciones
iniciales. Las parejas entre ventanas solo pueden añadir subidas.

Tomar \(b\) igual a \(t\) si se está en impar, o avanzar hasta el
primer impar siguiente. Quedan \(\lfloor s\rfloor\) bits controlados
en \(t\). La exclusión de rachas de ceros fuerza \(b-t<m/50000\).
Hasta \(t\), \(u_j\le u_t\), y después hasta \(b\) se añaden solo
ceros. Como \(T^jx\ge2^{-u_j}x\), se cumple la cota inferior de
altura. Para la superior usar F4-185 en \(t\),
\(T^b x\le T^t x\le 2^{s}+t/2\).
Finalmente, intersectar las marcas con cada parte usada de las
ventanas y la cola de ceros. En cada una caben a lo sumo \(r\)
fragmentos y su longitud total es inferior a \(m/50000\).
Esto da incluso \(25m/50000\).

## F4-204. Una cota simultánea para el camino restante

Fijar \(r\ge1\), \(\varepsilon>0\). Fuera de la misma excepción de
F4-203 y para \(X\) suficientemente grande, considerar **cualquier**
prefijo de \(U\) que termine a partir del corte, sin usar 1 como
entrada. Incluye toda primera llegada a un impar fijo pequeño
cuando esta existe. Sean \(P\) las subidas del prefijo y
\(A,B_e\) las longitudes en pasos de \(U\) de una selección de hasta
\(r\) intervalos disjuntos de exponentes constantes, agrupadas por
tipo como en (5) de Rachas mixtas. Entonces
\[
 \boxed{\quad
  P\ge1{,}115m,\qquad
  L A+\sum_{e\ge2}eB_e
       \le (g+\varepsilon)P-0{,}64m .\quad}                      \tag{3}
\]
En particular
\[
      P-A\ge\frac{(1-\varepsilon)P+0{,}64m+
                                  \sum_{e\ge2}e B_e}{L}.
\]

En efecto, partir cada intervalo en el corte impar, si lo atraviesa.
La parte anterior aporta a la izquierda de (3) a lo sumo
\(L\cdot26m/50000\). Si \(p\ge1{,}115m\) es el número de subidas
anteriores, aplicar F4-201 a la parte posterior. Su cota es
\(0{,}01m+O(1)+g(P-p)+o_r(P)\). La sustitución del error uniforme
por \(o_r(P)\) es lícita porque la altura inicial posterior es
\(O(m)\) y \(P\ge1{,}115m\). Incluso si la escala de la cola queda
acotada, (5) con un error \(\eta(H+P-p)+O_{r,\eta}(1)\) para todo
\(\eta>0\) da la misma conclusión. La cuenta de
[cuenta, veces y margen](lean/SumaDeRachas.lean) deja
\[
  L\cdot26/50000+0{,}01-1{,}115g\le -0{,}641 .
\]
Absorber los errores en \(\varepsilon P+0{,}001m\).
La prueba no fija un máximo para \(P\).

## F4-205. Aplicación a la población de Winkler

Sea \(W(X)\) el conjunto de impares \(1<x\le X\) que llegan a 1 y
satisfacen \(w_j/j\ge0{,}50016\) en la primera llegada. Por el
[teorema 1 de Winkler](https://doi.org/10.5281/zenodo.25106985)
se tiene \(|W(X)|\ge X^{0{,}999990}\) para todo \(X\) suficientemente
grande. En esta aplicación el teorema se usa como entrada de la
literatura, con los insumos analíticos indicados por su autor.

En \(W(X)\), el corte de F4-203 precede a la primera llegada a 1.
El cociente entre las excepciones a (3) y \(|W(X)|\) es a lo sumo
\[
                 O_r(X^{\,0{,}9999895-0{,}999990})
                   = O_r(X^{-1/2000000}).
\]
Así, al menos \(X^{0{,}999990}-O_r(X^{0{,}9999895})\) enteros cumplen
simultáneamente el requisito de Winkler y las restricciones de (3)
para cualquier selección permitida. La cota sobre la fracción
excepcional se refiere a muestreo uniforme dentro de \(W(X)\).
No se usó una hipótesis de bits independientes condicionados a llegar
a 1. El exponente del cociente es pequeño y las fechas de entrada no
son efectivas.

**Límites de la comprobación.** Lean comprueba las desigualdades
numéricas de una ventana y la suma determinista de sus márgenes bajo
los supuestos explícitos en ambos archivos. La estimación de colas,
el traslado de poblaciones, el argumento con el teorema del subespacio
y el recuento externo de Winkler quedan fuera de esos enunciados.
