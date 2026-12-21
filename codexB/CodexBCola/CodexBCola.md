# Codex B · Qué pueden añadir todos los tritos que faltan

20 de diciembre de 2026 · HP · [Bandas de Astra](../../depuracion/fase4_20261218/SALIDA_BANDAS.md) · [Muestra inicial](../CodexBMargen/CodexBMargen.md)

**Prueba escrita y recuento externo.** Fijada cualquier palabra de
\(J=389\) pasos con \(3^W>2^J\), al pasar de 254 tritos del padre a
todos los niveles superiores juntos, la medida de columnas que adquieren
por primera vez un pase a **cualquier banda** es menor que **0,00000257632**.
Se promedian todas las columnas de esa palabra. La cota es uniforme
en la palabra. No está condicionada a un valor de los primeros 254 tritos.

**Medición.** Raíz → padre \(x=262143+589824t\) → 373 bits y 14 tritos
de t → ampliación a 254 tritos de t. En 4096 sorteos cruzados con el
filtro de pendiente, 1837 quedan sin pase a ninguna banda, incluso a
esa precisión. La estimación es **431,12 por mil millones del padre**.
Del marco podrían caer en total menos de **0,00248 por mil millones
del padre** en todos los niveles que faltan. El error muestral es mucho
mayor. [Síntesis y contraste](CodexBSintesis.txt).

## Una sola fecha por exceso

Se usa \(T(y)=y/2\) en par y \((3y+1)/2\) en impar, continuando tras
1. Sea \(Z=T^J x,\ W=w_J(x)\), con \(w_i\) el número de impares
anteriores al índice i. Supongamos \(J\ge1,\ x>0,\ 3^W>2^J\).
En la banda h se exige
\[
 T^d y=V=3^h(Z+1)-M,\quad 1\le M\le2^h,\quad
 p=w_d(y)-h,\quad e=p-W,\quad \lambda=2^{d-J}3^{-e}\le1 .
\]
En empate se requiere \(y<x\). El presupuesto \(u=2+b\) para b tritos
de t pide \(e\le u\). Se permite \(y\ge x\) si la pendiente es estricta.
Siempre \(y>0\), pues el destino es positivo.

Si hay pase, tomar en el mismo destino el de menor peso y luego el de
menor reloj. Su precio implica \(p>0\), pues \(2^d3^W\le 2^J3^p\).
El reloj es positivo. Desde todo prefijo no vacío de longitud i se tiene
\[
             \lambda 3^{w_i(y)}\ge 2^i .                         \tag{1}
\]
En caso contrario, el sufijo daría un pase estricto al mismo destino
con peso menor o con el mismo peso y reloj menor. Esta reducción evita
cualquier hipótesis sobre el tamaño del representante. En particular,
el primer bit es impar, \(2/3\le\lambda\le1\), y para cada entero e hay
a lo sumo una fecha d, independiente de la banda. Para \(e>0\) se tiene
\(K=\lceil e\log_2 3\rceil,\ d=J+K-1\), descartando
\(3\cdot 2^{K-1}<2\cdot3^e\).

## Una ventana común sin trasladar el representante

Por expansión de la fórmula de T se obtiene
\[
 \frac{2^d V}{3^{p+h}}
   =y+\sum_{\substack{0\le i<d\\T^iy\ {\rm impar}}}
          \frac{2^i}{3^{w_i(y)+1}} .
\]
Cada término es a lo sumo \(1/3\) por (1), incluyendo el primero.
Cambiar V por el extremo superior de su banda añade a la izquierda
a lo sumo \(2^d/3^p\le2^J/3^W<1\). Por tanto
\[
 q=\left\lfloor\frac{2^d(Z+1)}{3^p}\right\rfloor,\qquad
                   0\le q-y\le\lceil d/3\rceil .                \tag{2}
\]
En el barrido se obtiene h de \(w_d(y)-p\), sin sumar un coste por
cada banda. [CodexBBandas](CodexBBandas.py) recorre los excesos de menor
a mayor, filtra bloques por (1) y verifica los destinos. Se puede cortar
en \(e\ge-J\) porque \(1\le p\) y \(W\le J\).

Hay una mejora para estimar la cola. Denotar la suma aditiva por C y
\(r_i=2^i/3^{w_i(y)}\). Si el bit es impar,
\(r_i-r_{i+1}=r_i/3\). Si es par, \(r_{i+1}-r_i=r_i\le1/2\) porque
\(r_{i+1}\le1\). Con \(l=w_d(y)\) se obtiene
\[
 3C\le l,\qquad 2C=2-2r_d+2\sum_{i\ {\rm paridad\ par}}r_i
        \le 2+d-l,\qquad 5C\le d+2.
\]
Por tanto basta \(0\le q-y\le\lceil(d+2)/5\rceil\).
El barrido finito mantiene la ventana más amplia (2).

## Inyección de las columnas en los primeros k bits

En una palabra fija con f tritos ya fijados de x,
\(x=x_0+2^J3^f t'\) y \(Z=Z_0+3^{W+f} t'\). Para un padre y una
palabra de 389 bits, **f vale 2** por el factor 9 del paso de t.
Esto conserva los dos tritos que distinguen a los padres de una misma
cabecera. Para cada \(e>f\), poner
\[
     m=3^{e-f},\qquad k=\lceil\log_2 m\rceil,\qquad
     d=J+\lceil e\log_2 3\rceil-1.
\]
Entonces \(k\le d\). Para \(0\le t'<m\) el entero
\[
 q(t')=\left\lfloor \frac{2^d}{m}
  \left(t'+\frac{Z_0+1}{3^{W+f}}\right)\right\rfloor
\]
toma residuos distintos módulo \(2^k\). Si la diferencia de dos pisos
es \(2^k a\), la diferencia de errores al quitar los pisos es menor
en valor absoluto que uno. Multiplicando por \(m/2^k<1\),
\(\lvert 2^{d-k}(t'_1-t'_2)-m a\rvert<1\). El entero se anula y
la coprimalidad obliga a \(t'_1=t'_2\).

Para cada desplazamiento permitido se inyectan los candidatos en
residuos de y módulo \(2^k\) que cumplen \(3^{w_i(y)}>2^i\) para
\(1\le i\le k\), por (1) y coprimalidad. La paridad hasta k está
en biyección con los residuos módulo \(2^k\), pues sumar \(2^i\)
cambia el bit en i dejando los anteriores fijos. Llamar \(A_k\)
a la cantidad de palabras que cumplen esas desigualdades.

Si el primer pase de una columna ocurre en el exceso e, se puede usar
la reducción a peso mínimo y reloj mínimo sin bajar de e. Para esta
decisión sólo se usan sus primeros e tritos, por el traslado de
[PrecioLibre.clase](../../depuracion/fase4_20261218/lean/PrecioLibre.lean).
Disponer de más tritos conserva un pase anterior. Los primeros pases de
exceso e tienen así medida relativa a las columnas de la palabra a lo sumo
\[
 \mathbf1_{3\cdot 2^{d-J}\ge 2\cdot3^e}
     (1+\lceil(d+2)/5\rceil) A_k/3^{e-f}.                       \tag{3}
\]
Se usa la medida uniforme de cilindros ternarios, válida también como
cota en cada truncamiento finito. El índice h lo determina y. No se
multiplica por la cantidad de bandas.

## Sumar (3) hasta infinito

[Dos recuentos](CodexBCota.py) calculan \(A_k\) hasta k igual a 1213.
Uno añade el último bit y descarta pesos insuficientes. El otro resta
las palabras que cruzan el suelo por primera vez. En cada fecha de
subida del suelo sólo se sale desde el peso mínimo anterior, con bit
cero. De las palabras de ese peso se restan los primeros cruces
anteriores con su número binomial de terminaciones.

Para \(e\ge n=768\), usar \(3^{63}<2^{100}\).
Toda palabra admisible tiene peso mayor que \(63k/100\). Al sumar el
peso auxiliar \((5/3)^{w_k}\) sobre todas las palabras binarias se obtiene
\[
 A_k/2^k\le (4/3)^k(3/5)^{63k/100}
    <(29/30)^k<(19/20)^{e-f},
\]
pues \(3^{20}>2^{31}\), \(k>31(e-f)/20\) y las demás comparaciones
se verifican con enteros elevados a 100 y 20. Usar \(2^k/m<2\),
\(d<J+2e\) y la ventana (2). La suma desde n queda por debajo de
\[
        \frac{40}{3}(J+5+2n+38)(19/20)^{n-f}.
\]
Esta fracción más la suma exacta para e de 257 a 767 da la
[cota anunciada](CodexBCota.txt). Los umbrales se controlan con
fracciones antes de presentar decimales.

## Alcance en 262143

Se conserva el [marco de 4096 pares](../CodexBMargen/CodexBMargen.md).
Para cada uno se sortearon de antemano [240 tritos más](CodexBAltas.txt)
uniformes e independientes de los primeros. El primer cálculo ajusta
el origen bit a bit. El [segundo](CodexBVentanas.py) reconstruye el
origen invirtiendo la palabra, usa el representante grande de Astra y
su ventana de F4-269. Coinciden los seis campos de cada una de las
[4096 filas](CodexBBandas.csv). El exceso 257 codifica ausencia hasta
256. Las cuentas sin pase a ninguna banda a fecha 389 son 1865 con
14 tritos del padre, 1844 con 30 y 1837 con 62, 126, 190 y 254.

Por [F4-261](../../depuracion/fase4_20261218/CEROS_AISLADOS.md),
una columna sin pases a fecha 389 puede continuar con unos sin cierre
a esa precisión. A cualquier profundidad binaria finita se realiza la
prolongación con tritos fijos. Un cierre anterior persistiría. En un
árbol finito que también lee tritos hay una precisión máxima. Cada
columna sin pases hasta esa precisión impide cerrar la casilla original
entera por D o por L y R. La proyección a 14 tritos no reduce la masa
normalizada, ya que se retiene una casilla si queda siquiera una
columna obstructora. El argumento se refiere a cubrir casillas enteras
de 373 bits. No afirma que cada extensión binaria esté obstruida, ni
que exista un natural sin socio menor. El natural que realiza un
prefijo puede variar. Tampoco excluye otras formas de demostrar la
propiedad para todos los miembros.

El marco tiene masa \(M=961,271560551\ldots\) por mil millones del
padre. Sea p la probabilidad de no tener ningún pase hasta el exceso
256 dentro del marco. Si la masa resistente a todos los tritos fuera
a lo sumo 100 por mil millones, \(p\le100/M+0,00000257632<1/9\).
Con 360 se obtiene \(p<3/8\). Bajo sorteos independientes se aplica
\(\Pr(X\ge1837)\le(1+p(a-1))^{4096}/a^{1837}\) con \(a=4,4/3\)
respectivamente. Las cotas son \(10^{-594}\) y \(10^{-19}\).
Son cotas de cola del modelo de muestreo. La población completa
sigue sin contarse.

## Reproducción

```bash
d="$HOME/lab_A/codexB/CodexBCola"
m="$HOME/lab_A/codexB/CodexBMargen"
c="$HOME/lab_A/depuracion/fase4_20261218/control"
tmp=$(mktemp -d "$HOME/trabajoB/CodexBCola_XXXXXXXX")
python3 -B -I "$d/CodexBBandas.py" --margen "$m" --altas "$d/CodexBAltas.txt" --salida "$tmp/bandas.csv"
cmp "$tmp/bandas.csv" "$d/CodexBBandas.csv"
python3 -B -I "$d/CodexBVentanas.py" --control "$c" --indices "$m/CodexBIndices.txt" --altas "$d/CodexBAltas.txt" --referencia "$tmp/bandas.csv" --salida "$tmp/ventanas.csv"
python3 -B -I "$d/CodexBCota.py" --fecha 389 --cola 768 --desde 64 --fijos 2
python3 -B -I "$d/CodexBSintesis.py" --margen "$m" --bandas "$tmp/bandas.csv"
```
