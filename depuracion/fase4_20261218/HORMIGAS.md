# Hormigas y Cigarras · Un plazo logarítmico para cada distancia

[Ensayo anterior](../gao20260920/Ensayo_finito.md) · [Distancias de Cigarras](../revision20261210/CIGARRAS_DISTANCIAS_CRECENTES.md) · [Aplicación a los mínimos](#f4-234-las-dos-clases-de-cada-mínimo)

Se usa \(T(x)=x/2\) en los pares y \(T(x)=(3x+1)/2\) en los impares,
en positivos, también tras visitar 1. El peso \(w_j\) cuenta impares en
los sitios de 0 a \(j-1\). Una reunión equilibrada exige igualdad de
sitio y de peso **al mismo reloj**. Perdura al avanzar.

Para todos \(x,y\ge1\), todo paso impar \(a>0\) y todo \(n\ge0\) con
\[
               3^n|y-x|^5\le32^n ,
\]
hay un \(r<2^{n+10}\), \(r\ge0\), tal que los dos orígenes
\[
    x+a(r+2^{n+10}q),\quad y+a(r+2^{n+10}q),\qquad q\ge0 ,
\]
se reúnen equilibradamente en \(n+10\). Para \(D=|y-x|\ge1\) basta
\(n=\lceil\log_2 D/(1-\log_2(3)/5)\rceil\), con coeficiente
aproximado 1,464113. En particular se cubren **todas** las distancias
de 1 a \(\lfloor(32/3)^{n/5}\rfloor\). Se elige el inicio de cada
pareja. Esto no fija un cuantil ni demuestra la reunión de un par
de enteros dado. Los plazos se miden en pasos del atajo.

## F4-230. Una decisión local

Para dos sitios \(X,Y\) escribir \(g=w_Y-w_X\) y
\(3^{g^-}Y=3^{g^+}X+d\), con \(g^\pm=\max(0,\pm g)\).
Con el bit \(i\) de \(X\) se tiene \(b=(d+i)\bmod2\) para \(Y\).
Entonces
\[
 h=g+b-i,\quad e=h^++i-g^+,\quad
 2d'=3^ed+3^{h^-}b-3^{h^+}i,\qquad 2e+|g|=|h|+i+b.
\]
El nuevo estado es \((h,d')\). Cambiar el orden de los sitios invierte
ambos signos. En los programas externos se usa el orden con \(g=k\ge0\).
En [la prueba de un paso](lean/HormigasPaso.lean) se conservan los signos.

Al inicio \(g=0,d=y-x\). En una progresión con coeficiente impar
de \(X\), elegir \(i\) fija un bit del parámetro. La nueva pendiente
es la antigua por \(3^i\), de nuevo impar. La misma propiedad se
conserva para \(Y\). Cada sucesión elegida produce un único resto del
parámetro. El estado \((0,0)\) garantiza la reunión. Esta implicación
es el teorema `realiza`.

Se busca una función entera \(V(k,d\bmod2^m)\ge0\), para
\(0\le k\le K\), que permita elegir \(i\) de modo que
\[
  |h|\le K,\qquad V'+q(i+b)\le V+2p.                       \tag{1}
\]
Aquí \(p/q\) es el presupuesto por sitio y \(V'\) usa el nuevo estado
en el orden indicado. Hay que poder decidir tanto con el bit superior
de \(d\) apagado como encendido. Son los dos levantamientos módulo
\(2^{m+1}\), suficientes porque se divide por 2. Se parte de cero y se
sustituye cada valor por el máximo entre sí mismo y
\(\max_{\rm bit}\min_i(V'+q(i+b)-2p)\), omitiendo transiciones fuera
del dominio. Sólo interesa verificar (1) para el resultado. En el
ensayo \(p/q=1/4,m=5,K=3\) bastaron 128 filas y 29 pasadas.

## F4-231. Dos tablas y un tramo final

El [generador](control/reglaHormigas.cpp) trabaja con las ecuaciones.
El [contraste](control/cotejarHormigas.py) toma dos enteros de las
paridades requeridas, les aplica \(T\) y extrae las filas siguientes
con los saltos afines de 1, 3 o −3. Prueba las dos posibilidades de
(1) por columnas de bytes sin préstamos entre ellas. Los
[datos y huellas](evidencia/reglaHormigas.txt) permiten reconstruir
las tablas sin guardar los vectores intermedios.

\(p/q\) | \(m\) | \(K\) | Pasadas | Casos con el bit nuevo | Máximo inicial | Máximo global
---|---:|---:|---:|---:|---:|---:
1/5 | 17 | 6 | 452 | 1 835 008 | 20 | 24
3/16 | 20 | 12 | 930 | 27 262 976 | 66 | 80

Para el [tramo final](control/finalHormigas.cpp) se marca \((0,0)\)
en el tiempo cero y se añade un estado cuando alguno de sus dos
hijos ya está marcado. Se impone \(0\le k\le6,-2^{18}\le d<2^{18}\)
durante esa construcción. En 23 pasos quedan marcados los **719781**
estados que cumplen \(3^{\lfloor(6-k)/2\rfloor}|d|\le123000\).
Se cotejan todas las marcas hasta 23 y los trece casos iniciales
de la sección siguiente. Un estado no marcado puede tener otras salidas.

## F4-232. Demostración del plazo

Para \(p/q=1/5\), si \(t\) es una cota admisible del potencial y
\(u\) la siguiente, tomar
\[
 F(g,t,j)=3^{\lfloor(t+30-5|g|+2j)/10\rfloor},\qquad
 E_j=3^{\lfloor(84+2j)/10\rfloor}.
\]
De \(2|d'|\le3^e|d|+3^{|h|}\), la identidad de \(2e\) y (1) resulta
\[
 2F(h,u,j)|d'|\le F(g,t,j+1)|d|+E_j.
\]
En el término del error se usa \(u+30+5|h|\le84\). Con
\(A_0=0,\ A_{j+1}=2A_j+E_j\) se tiene
\(A_{j+5}=3A_j+242757\cdot2^j\) y \(A_j\le8500\cdot2^j\) por
inducción, comprobando los cinco primeros casos.

Si \(n\ge13\), poner \(j=n-13\). La hipótesis sobre \(D\) da
\(F(0,20,j)D\le114500\cdot2^j\), pues
\(3^{12}32^{13}\le114500^5\). Por tanto
\(F(0,20,j)D+A_j\le123000\cdot2^j\).
Cada paso elegido mantiene esta última desigualdad bajando el índice
en uno y usando el potencial y la distancia nuevos. Al llegar a cero
rige el tramo final de 23, de donde \(j+23=n+10\). Para \(0\le n<13\)
se comprueba directamente el intervalo del enunciado.

Con [máscaras](lean/MascaraSaltos.lean), [lectura del potencial](lean/HormigasLectura.lean),
[remate](lean/HormigasRemate.lean) y [cotas enteras](lean/HormigasCota.lean),
el [generador de pruebas](control/formalHormigas.py) usa un bit por
estado en cada subnivel. El núcleo comprueba las inclusiones mediante
`decide +kernel`, incluidos los dos signos de \(g\). La tabla final
se genera de nuevo con pares positivos. La conclusión `distancia`
carece de hipótesis sobre tablas. [Axiomas y reproducción](evidencia/hormigasAxiomas.txt).

### Otra pendiente, con verificación externa de la tabla

Bajo (1) poner \(B=3^{V/(2q)-|g|/2}|d|\). Entonces
\[
 B'\le (3^{p/q}/2)B + 3^{V'/(2q)+|h|/2}/2 .
\]
Con \(3/16\), \(B_0\le16D\), el factor es menor que \(5/8\) y el
término adicional menor que 5700. Si \(3^{3n}D^{16}\le2^{16n}\),
al cabo de \(n\) pasos \(B_n\le16+8\cdot5700/3<16000\).
Así \(|d_n|\le16000\cdot3^6\). Se baja el desnivel de hasta 12 en
40 pasos a lo sumo por la prueba de abajo. Queda una distancia a lo
sumo \(16000\cdot3^6+3^{12}\), que admite \(n'=35\) en el primer
resultado. Total, a lo sumo \(n+85\). Como \(3^{15}<2^{24}\),
se cubren, en particular, **todas** las distancias hasta
\(\lfloor2^{7n/10}\rfloor\). La prueba usa el contraste externo de la
tabla 3/16. La certificación en Lean de la tabla 1/5 es independiente.

## F4-233. Tras un prefijo ya fijado

Sean \(x,y\) los orígenes y \(j\) la longitud fijada. Considerar
\(x+2^ja t,y+2^ja t\), con \(a\) impar y \(t\ge0\).
Al llegar a \(j\) los sitios varían con pendientes impares
\(3^{w_j(x)}a,3^{w_j(y)}a\). Sea \(W\) el mayor peso, \(v\) el menor
y \(k=W-v\). Orientar los sitios con \(g=k\). Para volver al nivel cero
se aplica lo siguiente.

* Para \(k>0\), sea \(s=\nu_2(3^k-1)\). Si \(2^{s+1}\nmid d\),
  dar bits cero hasta que la constante sea impar, en a lo sumo \(s\)
  pasos. Si \(2^{s+1}\mid d\), dar un uno. La constante se vuelve
  \((3d+1-3^k)/2\) y su valoración es \(s-1\). Dar ahora esos ceros.
* Al llegar a un impar \(z\), \(2|z|\le3|d|+3^k\).
  Un uno baja el nivel a \(k-1\) y da \(e=(z-3^{k-1})/2\).
  Por tanto \(4(|e|+3^{k-1})\le3(|d|+3^k)\).

Como \(s=1\) para \(k\) impar y \(s=2+\nu_2(k)\) para \(k\) par,
al sumar \(s+1\) por nivel se gastan a lo sumo
\[
 C(k)=2k+3m-\operatorname{popcount}(m)\le7k/2,\quad m=\lfloor k/2\rfloor .
\]
Se usa \(\sum_{i=1}^m\nu_2(i)=\sum_{r\ge1}\lfloor m/2^r\rfloor
=m-\operatorname{popcount}(m)\) por expansión binaria. El
[argumento en Lean](lean/HormigasTorre.lean) usa directamente
\(C(2m)=C(m)+3m+\lceil m/2\rceil,\ C(2m+1)=C(2m)+2\).
En el nivel cero queda \(4^k(|d_0|+1)\le3^k(|d|+3^k)\).

Hay una cota que sólo usa los pesos. A lo largo del prefijo
\(M=|d|+3^{|g|}\) cumple \(2^{i+b-e}M'\le3^e M\).
Para 00 se divide \(d\) por dos. Para 11 se usa
\(2|d'|\le3|d|+3^{|g|}-1\). Si las paridades difieren y baja el
nivel, \(2|d'|\le |d|+3^{|g|-1}\). Si sube, se usa
\(2|d'|\le3|d|+1\) con \(|d|\ge1\). Aquí \(e\) es el aumento de
\(W\) e \(i+b-e\) el de \(v\). Multiplicando,
\[
  2^v(|d|+3^k)\le 3^W (|y-x|+1),\qquad
  |d_0|+1\le(3/2)^{W+k}(|y-x|+1).
\]
En consecuencia, si \(f\ge W+k\) y
\[
  3^n\bigl(3^f(|y-x|+1)\bigr)^5\le32^n(2^f)^5 ,
\]
bastan \(l\le C(k)+n+10\) bits **adicionales**. Existe
\(r<2^l\) para el que toda la familia \(t=r+2^l q\) se reúne con
peso igual en \(j+l\). Lo prueban [el transporte](lean/HormigasCasilla.lean)
y los teoremas finales `tras_bits`, `corte389` y `dificil`.

Con \(j=389,\ y=x-1>0\), \(k\le389\), \(f=778,n=668\) bastan
**2035** bits adicionales. Para \(x\equiv65535\bmod 65536\),
los pesos en 16 son 16 y 15. Así \(k\le374\), \(f=763,n=655\)
y bastan **1968**. Se puede tomar \(a=3^{2+b}\) para conservar
también \(b\) cifras ternarias del parámetro. Frente a la
[subprogresión previa](DENSIDADES_DE_PADRES.md) se prescribe
de antemano el vecino, con un plazo explícito.

## F4-234. Las dos clases de cada mínimo

Para los [6800 mínimos](GIRO_MINIMO.md) en \(K=373\) se aplica
[el constructor](control/vecinoForzado.py) a \(x=P_r(t)=r+589824t\)
y \(x-1\), después del prefijo. Se permite pasar al tramo final
antes del plazo si éste ya basta. Sólo se especifican paridades de
uno de los sitios y se resuelve la congruencia final de pendiente
impar. En [cada fila](evidencia/vecinosForzados.csv), para \(b=0,14\)
se obtiene una progresión de parámetros
\[
 t'= t+2^{373}3^b(q_b+2^l u),\qquad u\ge0 .
\]
La cita con \(P_r(t')-1\) ocurre a más tardar en \(389+l\).
Por ejemplo para \(r=287983,t=22345527\), \(l=129\) y
\(q_{14}=25784558619108810484412751569202476500\).

Entre los mínimos que aún estaban en casillas abiertas tras
[F4-229](AVISO_PREVIO.md) se usaron de 36 a 155 bits. Eran 6153
en binario y 5440 en el cruce con catorce tritos. En ninguno de
esos dos conjuntos salió \(q_b=0\). El [resumen](evidencia/vecinosForzados.txt)
distingue claramente el residuo nuevo del entero que dio la casilla.
El coste máximo de 155 se da en \(r=403615,t=33421133\).
Esto **no altera** el porcentaje de casillas completas a 373 bits.

La [prueba de cada familia](lean/HormigasMuestra.lean) vuelve a
iterar \(T\) desde el representante binario desplazado, coteja los
dos pesos, comprueba \(3^{14}q_{14}\equiv q_0\bmod 2^l\) y levanta.
El [generador](control/formalMuestra.py) comprueba por separado
la pertenencia de los 6800 pares a la lista de mínimos. Véanse las
[consultas de axiomas](evidencia/muestraAxiomas.txt). La
minimalidad finita y la cuenta de casillas pendientes usan los
controles externos de las notas citadas.

## Reproducción

Desde esta carpeta, con g++, Python 3 y Lean 4.35.0-rc2 para los
dos últimos comandos, [el control](control/comprobarHormigas.sh)
reconstruye los datos en una carpeta temporal. Las salidas formales
incluyen la versión, la reproducción en `leanchecker` y la consulta
de axiomas. La prueba del censo es independiente de la de las tablas.

    bash control/comprobarHormigas.sh datos 1
    bash control/comprobarHormigas.sh formal 2
    bash control/comprobarHormigas.sh muestra 3
