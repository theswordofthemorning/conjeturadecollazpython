# Escasez de valoración uno, sin tope de tiempo

F4-186 a F4-190. Demostración escrita con certificado aritmético.
Se usa el [atajo \(T\)](PESO.md), con los mismos \(b_i,w_j,u_j\),
\(\lambda=\log_2 3\) y \(\delta=2-\lambda=0{,}415037499\ldots\).
Los subíndices de \(T\) cuentan divisiones por dos, una en cada paso.
En los impares positivos se usa también
\(U(x)=(3x+1)/2^{\nu_2(3x+1)}\). Un paso de \(U\) cuenta un impar.

[Mike Winkler](https://doi.org/10.5281/zenodo.25106985) estudia la
proporción de entradas impares al llegar por primera vez a 1.
[F4-205](RACHAS_Y_RELOJ.md#f4-205-aplicación-a-la-población-de-winkler)
usa su cota inferior para esa población. Aquí la desviación se formula
con la frecuencia de parejas de entradas impares consecutivas.

## Resultado y comparación

Fijar cualquier impar positivo \(a\). Entre los impares positivos
\(x\le X\) cuyo primer encuentro con **el valor \(a\)** bajo \(U\)
ocurre a los \(r\ge0\) pasos, contar los que emplean valoración uno
\(N_1\) veces con
\[
                N_1\le\delta r+\tfrac1{200}\log_2 X .            \tag{1}
\]
El recuento, sumado sobre **todos** los \(r\), es
\[
                             O(X^{499/500}).                     \tag{2}
\]
La constante es absoluta. No hay techo para las alturas intermedias,
ni límite para las valoraciones, ni hipótesis de convergencia. Se
puede incluso reunir en (2) la unión para un conjunto cualquiera
de a lo sumo \(X^{249/500}\) destinos. La magnitud de \(X\) para que
el ahorro sea apreciable puede ser enorme.

El [trabajo de u/cassian_mahler sobre antecesores de Siracusa,
teoremas 1 y 2](https://rstation.ai/problems/collatz/papers/349)
plantea esta cuenta para \(N_1\le\theta r\). Obtiene exponentes más
fuertes hasta \(\theta=1/4\) en la variable \(X/a\) para \(X\ge a\)
y detecta la barrera de su método en \(\delta\).
Aquí se llega a \(\theta=\delta\) con margen aditivo, en la variable
\(X\). La [familia de destinos variables](FRANJA_CRITICA.md)
impide reemplazar \(X\) por el solo cociente en el extremo.
Como antecedente del control de paridades a tiempos logarítmicos,
véase [Inselmann](https://arxiv.org/abs/2402.03276).
Las demostraciones siguientes son directas. No se afirma prioridad.

## F4-186. Del reloj de impares al de divisiones

Para \(j\ge0\) escribir
\[
 E_j=\#\{0\le i,\ i+1<j:b_i=b_{i+1}=0\},\quad
 V_j=\#\{0\le i<j:b_i=b_{i+1}=1\},\quad D_j=E_j-u_j .
\]
\(E_j\) usa solo los \(j\) bits internos. \(V_j\) ve también el
destino. Si se cuentan los \(00\) con el mismo convenio que \(V_j\),
su diferencia con los \(11\), en el orden \(11\) menos \(00\), es
\(\sum_{i<j}(b_i+b_{i+1}-1)=2w_j+b_j-b_0-j\).
Por ello
\[
               V_j-\delta w_j\ \ge\ D_j-1.                      \tag{3}
\]
Si ambos extremos son impares hay igualdad con \(D_j\) sin el \(-1\).
En ese caso \(j=\sum_{\ell=1}^r v_\ell,\ r=w_j,\ N_1=V_j\), donde
\(v_\ell\) son las valoraciones consecutivas, y
\(E_j=\sum_\ell (v_\ell-2)_+\). Una primera visita a un impar desde
un impar equivale al mismo requisito al mirar todos los pasos de \(T\).
Las cantidades \(u_j\) se suman al concatenar palabras y \(E_j,D_j\)
son superaditivas. Al unir dos palabras puede aparecer otro \(00\).

**Enunciado común.** Sea \(I\) cualquier intervalo de \(2^m\) enteros
positivos, con \(m\) entero. Para cualquier constante fija \(K\ge0\),
fuera de \(O_K(2^{499m/500})\) inicios de \(I\) se tiene simultáneamente
\[
     j\ge m/2,\quad u_j\le m+K
             \quad\Longrightarrow\quad D_j>m/200                 \tag{4}
\]
para \(m\) suficientemente grande en función de \(K\).
Se probará con una holgura lineal. No se cuenta una excepción por
cada una de las infinitas fechas.

## F4-187. Una ventana de bits

Fijar \(d=201/100000>1/500\). Los parámetros serán ternas \((c,c',t)\),
\(p=c'-c\ge0,\ t>0\), con
\[
 pt\le1/20,\qquad
 A=2^t,\quad Z=2^{tc'},\quad H=3^{tc},\quad
 Z<2A,\quad Z<2H,\quad (2A-Z)(2H-Z)\ge A Z^2 .                  \tag{5}
\]
En una palabra de \(L\) bits equiprobables independientes, para
cualquier \(q\le L\),
\[
  \mathbb E\,2^{-t(E_q-c u_q)}\ll_{c,c',t} 2^{-tpq}.              \tag{6}
\]
En efecto, añadiendo un bit independiente de borde y contando
también el último par \(00\), la matriz por paso de la esperanza
multiplicada por \(2^{tpq}\) es
\[
 M=\tfrac12 \begin{pmatrix} Z/A&Z\\ Z/H&Z/H\end{pmatrix}.
\]
La fila es el bit actual y la columna el siguiente. El factor de
la fila impar proviene de \(1-\lambda\). Por (5) el vector
\(v=(1,Z/(2H-Z))\) es positivo y \(Mv\le v\). En particular
\(M^q\mathbf1\le v/\min_i v_i\). Quitar el bit de borde cuesta como
máximo \(2^t\), lo que prueba (6), también si \(q=0\).

Si \(q\) maximiza \(u\) entre 0 y \(L\), necesariamente la palabra
sufijo de longitud \(h=L-q\) tiene \(u_h\le0\). Para un sufijo justo
esto cuesta una probabilidad a lo sumo \(2^{-h/20}\). En efecto su
peso es al menos \(6309h/10000\), por \(3^{6309}<2^{10000}\).
Usar la media de \((17/10)^{w_h}\), que es \((27/20)^h\), y
\[
       2^{500}10^{6309}27^{10000} < 17^{6309}20^{10000}.
\]
El sufijo y los \(q\) bits **internos** del prefijo son independientes.
Por (6) y la desigualdad de Markov, para un \(q\) fijado la
probabilidad de que sea máximo y de que
\[
                E_q-c u_q < pL-dm/t                              \tag{7}
\]
es a lo sumo una constante por
\(2^{-dm}2^{(tp-1/20)(L-q)}\le2^{-dm}\).
Aquí y en adelante \(m\) es el ancho original, incluso si \(L<m\).
Por la misma cuenta sin sufijo, para un \(q\le L\) arbitrario la
probabilidad de \(E_q-c u_q < pq-dm/t\) es \(O(2^{-dm})\).
Sumar sobre todos los \(q\) cuesta un factor \(L+1\).

## F4-188. Todos los cortes a la vez

Desde un instante \(b\) con \(u_b=\max_{i\le b}u_i\), considerar
\(s=m-u_b\). Si \(s<0\) no abrir ventana. En otro caso usar
\(L=\lfloor s\rfloor\) bits desde \(x_b\). Escribir
\(\Delta u_q=u_{b+q}-u_b\), \(e_q=E_q(x_b)\). Por
[el control del corte](PESO.md#f4-185-un-corte-con-control-punto-a-punto)
se pueden excluir a la vez todos los fallos de la sección precedente
para todas las parejas \((b,w_b)\), \(0\le b\le19m\), y todas las
ternas de la tabla más las dos auxiliares. El coste en fracción de
\(I\) es
\[
                O((m+1)^5 2^{-dm})=O(2^{-m/500}).
\]
Solo se usó la ley de bits de la palabra en intervalos enteros de
longitud \(2^L\) y luego el control de multiplicidad. No se supuso
independencia de una ventana respecto de la anterior.

Así, en un inicio restante, para **cada** terna de la lista se tiene
\[
 \begin{array}{ll}
   e_q-c\Delta u_q\ge pq-dm/t & (0\le q\le L),\\[2mm]
   e_q-c\Delta u_q\ge ps-dm/t-p &
         (q\text{ maximiza }\Delta u\text{ en }[0,L]).
 \end{array}                                                     \tag{8}
\]
La segunda línea paga \(p\) por el redondeo. Al trasladarse a dicho
\(b+q\) se está otra vez en un máximo global hasta ese instante, pues
\(\Delta u_q\ge0\). Puede ocurrir \(q=0\). Hay un número fijo de
aplicaciones de (8), sin exigir avance estricto del reloj.

## F4-189. Las 19 filas y el orden de uso

Poner \(c_0=0,\ R_0=0\). Las filas
\((100t_i,10000c_i)\) para \(i=1,\ldots,19\) son

```text
(26,1923) (26,3846) (39,5128) (78,5769) (78,6410)
(78,7051) (78,7692) (71,8396) (116,8827) (114,9144)
(92,9431) (73,9696) (58,9940) (47,10161) (39,10358)
(31,10542) (27,10700) (21,10852) (18,10985)
```

La terna de la fila \(i\) es \((c_{i-1},c_i,t_i)\).
Escribir \(p_i=c_i-c_{i-1}\), \(R_i=R_{i-1}+d/t_i\).
Las auxiliares son \((1,1,1)\), con igualdad en el determinante,
y \((1,1{,}026,0{,}33)\). Se comprueba (5) y
\[
 \begin{array}{ll}
 R_i\ge d,\quad c_i-1-R_i\le-d &(1\le i\le16),\\
 c_{19}-1-R_{19}>0{,}0087,\qquad
 0{,}013-d/0{,}33>0{,}0069.&
 \end{array}                                                     \tag{9}
\]
El [certificado entero](control/ventanasCriticas.py) encierra las
raíces de orden \(10^6\) de 2 y 3 en escala \(10^{15}\). Para
multiplicar en esa escala divide por \(10^{15}\) truncando por abajo
o añadiendo una unidad por arriba. Por inducción, las potencias por
cuadrados dan cotas dirigidas, incluidas las que validan las propias
raíces. Los exponentes restantes son enteros. La [salida](evidencia/ventanasCriticas.csv)
incluye el margen inferior del determinante de (5) en milmillonésimas
y el saldo \(c_i-1-R_i\) redondeado hacia abajo en las mismas unidades.
En la fila auxiliar 0 se da el último margen de (9).

### Uso de la tabla

Fijar \(j\) como en (4) y empezar con \(b=0,\ i=19\).
En cada etapa se tiene \(b\le j\), un máximo hasta \(b\), y
\(b\le(19-i)m\). Escribir
\[
        F(b)=E_j-E_b-(u_j-u_b).
\]
El objetivo en esa etapa es
\[
           F(b)\ge(c_i-1)s-R_i m-O_K(1),\qquad s=m-u_b.          \tag{10}
\]
El número de etapas es fijo. Se usa la tabla **de 19 hacia 1**.

* Si \(i=0\), basta \(E_j\ge E_b\) y \(u_j\le m+K\). Si \(s<0\)
  lo mismo da \(F(b)\ge-s-K\ge(c_i-1)s-R_i m-K\) para toda fila.
* Si \(s\ge0\) y \(j-b\ge L\), elegir un máximo \(q\) de la segunda
  línea de (8) y continuar en \(b'=b+q,\ i-1\). Allí
  \(s'=m-u_{b'}=s-\Delta u_q\). Aplicar (10) de esa fila y sumar
  la contribución del bloque. Se obtiene
  \[
  \begin{split}
  F(b)&\ge e_q-\Delta u_q+(c_{i-1}-1)(s-\Delta u_q)
                  -R_{i-1}m-O_K(1)\\
      &\ge(c_i-1)s-R_i m-O_K(1).
  \end{split}
  \]
  Esto admite \(L=0\). Incluso con \(q=0\) disminuye \(i\).
* Si \(0\le j-b<L\) e \(i\le16\), usar la primera línea de (8)
  con \((1,1,1)\). Da \(F(b)\ge-dm\), suficiente para (10)
  por (9) y \(0\le s\le m\).

Si se acaba así, en el inicio \(F(0)=D_j\ge0{,}0087m-O_K(1)\).
Queda el caso en que \(j-b<L\) en una de las tres primeras filas
utilizadas. Se puede entonces estimar **el recorrido entero** sin (10).

* Sin ventana completa, usar la auxiliar \(t=0{,}33\) con \(q=j\).
  Resulta \(D_j\ge0{,}026j-dm/0{,}33>0{,}0069m\) para \(m>0\).
* Tras una o dos ventanas completas, su primer corte fue un máximo en
  longitud \(m\). Por la segunda línea de (8) con esa auxiliar da al
  menos \(0{,}026m-dm/0{,}33-0{,}026\) en \(D\).
  Cada tramo posterior, incluido el incompleto, da al menos \(-dm\)
  por la auxiliar \((1,1,1)\). En conjunto se supera
  \(0{,}0069m-O(1)\).

Esto prueba (4), con holgura suficiente también para (3).
Las ventanas controlan solo hasta \(19m\) pasos. Para un \(j\) posterior
se usó en la base de (10) el gasto total disponible \(u_j\le m+K\) y
que ningún par \(00\) ya contado puede desaparecer.

## F4-190. Aplicación a una primera visita

Si \(x_j\) no se ha visitado antes, todos los puntos hasta \(j\)
son distintos. Una repetición adelantaría la llegada a \(x_j\).
El [recuento bajo \(32^n\)](INVERSA.md#cota-elemental-formalizada)
da \(\sum_{i<j}1/x_i\le928\). Por tanto
\[
 2^{u_j}=\frac{x}{x_j}
        \prod_{i<j,\ b_i=1}\left(1+\frac1{3x_i}\right)
       \le (x/x_j)\exp(928/3).
\]
Para \(x/x_j\le2^m\) se puede tomar \(K=500\) en (4).
En particular vale en todo \([1,2^m]\). Si se quita la primera
visita, por ejemplo dando vueltas después de llegar a 1, el producto
puede crecer sin límite y el enunciado sobre la escasez puede fallar.

Tomar \(m=\lceil\log_2 X\rceil\), \(I=[1,2^m]\). Para \(j\ge m/2\)
la excepción común de (4) cubre (1) simultáneamente para **todos** los
destinos impares. Para \(0\le j<m/2\) fijo y destino fijo hay a lo
sumo \(2^j\) inicios. Cada palabra da una función afín estrictamente
creciente. La suma de estos límites por destino es \(O(2^{m/2})\).
Multiplicar por a lo sumo \(X^{249/500}\) destinos da (2). Los
valores acotados de \(X\) se absorben en la constante.

En cada uno de los 6800 padres \(x=r+589824t\), \(0\le t<N\),
la misma conclusión a destino fijo con \(X=r+589824N\) da
\(O(N^{499/500})\) excepciones, con constante común. El reloj trata
la llegada a **un valor**. La cobertura binaria de los padres trata
un [encuentro con algún origen menor](PENDIENTE.md), posiblemente
a otra fecha. (2) no cubre por sí sola ninguna de sus clases restantes.

## Qué se certificó en Lean

[CuentaCritica](lean/CuentaCritica.lean) contiene los enunciados
`Visitas.un_destino` y `Visitas.uniforme`. Prueba (2) para \(X\)
entero desde 1, incluida (1), con una constante común positiva.
`Visitas.casos` filtra el intervalo inclusivo \([1,X]\). Para \(X\)
real se puede usar \(\lceil X\rceil\) como techo, conservando el
orden de la cota. El enunciado no da un umbral práctico de cálculo.
El paso entre las dos versiones usa que los umbrales crecen con \(X\).

La prueba formal llega al resultado por los siguientes lemas.

* [ParesCriticos](lean/ParesCriticos.lean) suma los pares \(00\)
  incluyendo el bit de destino. Para extremos impares da el mismo
  \(D_j\), para el resto puede superar en una unidad el interno.
  [RelojesCriticos.traduce_reloj](lean/RelojesCriticos.lean) prueba la
  expansión de Siracusa, incluidas las fechas intermedias pares.
* [PotenciaDirigida](lean/PotenciaDirigida.lean),
  [TestMatriz](lean/TestMatriz.lean) y [TablaCritica](lean/TablaCritica.lean)
  convierten el certificado entero en (5). La potenciación formal
  eleva la base al cuadrado. El control Python eleva al cuadrado
  la potencia intermedia. Lean redondea cada incremento de \(R_i\)
  por exceso a millonésimas, con saldo final \(8744/10^6\).
* [SufijoCritico](lean/SufijoCritico.lean),
  [MatrizCritica](lean/MatrizCritica.lean),
  [MediaSesgo](lean/MediaSesgo.lean) y [MediaMatriz](lean/MediaMatriz.lean)
  usan directamente la suma de
  \(2^{t(pq-E_q^{+}+cu_q)}(17/10)^{w_h}/(27/20)^h\).
  El signo \(+\) incluye el par de borde. El sufijo empieza en el
  bit \(q\), con \(h=L-q\) para un máximo y \(h=0\) para la otra
  prueba. La suma se descompone según la primera paridad, condicionando
  el siguiente bit en la matriz. Se amplía a \(2^{L+1}\) posibilidades
  para tener un bit libre al final.
* [FallosVentana](lean/FallosVentana.lean),
  [AnchoCorte](lean/AnchoCorte.lean) y [FallosCortes](lean/FallosCortes.lean)
  controlan el coste por cada pareja \((b,w_b)\) y luego la unión.
  [PotenciaFallos.ahorro](lean/PotenciaFallos.lean) absorbe
  \((m+1)^5\) con \(d-1/500\).
* [VentanaCritica](lean/VentanaCritica.lean) y
  [UsoVentanas.general](lean/UsoVentanas.lean) dan
  \(E_j^{+}-u_j\ge 69m/10000-519\) para \(K=500\), incluidas las
  terminaciones anticipadas. [PerdidaInicial](lean/PerdidaInicial.lean)
  usa [ColaTreinta.total](lean/ColaTreinta.lean) para la primera
  visita. [VisitasBreves](lean/VisitasBreves.lean) limita las
  fechas pequeñas por las dos preimágenes posibles de cada paso.

Para reproducir desde la carpeta de fase 4, con el `LEAN_PATH` de
las bibliotecas y objetos de la fase 3, ejecutar
`bash control/comprobarCritica.sh cuenta formal`.
El [control](control/comprobarCritica.sh) recompila los módulos locales
en una carpeta vacía y compara los [axiomas](evidencia/criticaAxiomas.txt)
y los [enunciados](evidencia/criticaEnunciados.txt).
`cuenta` se puede usar por separado sin Lean. El
[contraste por series](control/contrasteCritica.py) encierra logaritmos
y exponenciales con racionales y elige directamente un vector positivo
para cada matriz. También coteja la tabla de gastos de Lean.
