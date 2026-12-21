# Qué filas pueden admitir un falso positivo

F4-98 a F4-101. En todo el texto se usa \(T\) de [Afín](AFIN.md),
con \(T(1)=2\). \(w_i(x)\) cuenta impares entre las primeras \(i\)
entradas de \(x\). Las fechas de los dos caminos se permiten desde cero.
Se conserva el test completo de [F4-92](AFIN.md#cómo-se-hace-el-panel),
incluida la prohibición de que un sufijo fije el destino sin trasladar.

## Conclusión

Para \(m\ge2^{71}\), elegir un conjunto \(S\) de enteros \(B\ge78\)
distintos, con \(\#S=\lceil m/1000\rceil\), cada uno con un \(a\ge0\)
tal que
\[
                      1{,}0241<3^B/2^a\le1{,}0243.               \tag{1}
\]
Fijar \(H,J\ge0\). Para cada \(B\) probar \(n=m+2^H3^Bt\) en las
\(3^J\) columnas \(0\le t<3^J\). Si hay mayoría estricta de casillas
que pasan, existen
\[
               0<r<m,\qquad h\le H,\quad L\le J,\qquad T^Lr=T^hm. \tag{2}
\]
También vale para más filas, y para cualquier intervalo de \(N>0\)
columnas consecutivas no negativas con \(3^J\mid N\).
La elección de las filas puede hacerse tras cualquier umbral \(k\)
sin pasar de \(k+77+13606\#S\). F4-99 ya daba la implicación con
\(\lceil m/20\rceil\) filas positivas sujetas a (1).

**Dos cuantificadores.** Con \(m\) fijo, tener un socio menor con
plazos libres equivale a que existan \(S,H,J\) con mayoría, usando las
\(3^J\) columnas desde cero. Se permite elegir el inicio de la lista.
Si se tiene el socio, [LeyAfin.llenado](lean/LeyAfin.lean) llena todas
las filas suficientemente altas. En cambio, para la equivalencia
global se puede fijar un \(S(m)\) válido para cada \(m\) de antemano.
Si todos llegan a 1, el socio 1 funciona con \(J=1\) al primer paso
por 1 o 2. En la vuelta se usa (2) en el mínimo de una clase ajena.

Para restringir la equivalencia a los 6800 padres por encima del
umbral se emplea además la convergencia de los enteros positivos bajo
\(2^{71}\), comunicada el 15 de enero de 2025 por el
[proyecto de Barina](https://pcbarina.fit.vutbr.cz/).
Es la hipótesis `Base` en [LeyAltas.padres](lean/LeyAltas.lean).
El resultado local y la equivalencia individual prescinden de esa base.

**Límite.** Se reduce el número de filas, pero \(B\) puede ser grande
y la cantidad de columnas crece con \(J\). El criterio no da por sí
mismo un algoritmo más rápido ni una cota inferior para la fracción
de éxitos. El porcentaje garantizado de [Cifras](CIFRAS.md) corresponde
a otra población. En particular, las columnas del panel pueden aprobar
con un visitante mayor que el origen trasladado.

## Banda de un centro

Suponer que falla (2). Por [PanelAfin.marca](lean/PanelAfin.lean)
cada acierto exige un centro impar \(r>m\) con
\[
     T^Lr=T^hm,\qquad w_L(r)=w_h(m)+B,\quad h\le H,\quad L\le J.
\]
Los dos tramos llegan por primera vez a su destino. Si dos fechas
anteriores coincidieran, se podría trasladar el resto del camino
y llegar antes. Toda entrada de los dos caminos y el propio destino
son \(\ge m\). Una entrada inferior en la ruta del centro daría (2)
usando el sufijo. Una en la ruta de \(m\) daría (2) con \(L=0\).

Ahora [Producto](PRODUCTO.md) implica la hipótesis `Altos`. Para
cualquier tramo que llega por primera vez con entradas \(\ge2^{71}\),
\[
                 1\le\frac{2^dT^dx}{3^{w_d(x)}x}\le\frac{10241}{10000}.
\]
Al comparar en el destino común se obtiene
\[
       \frac{1}{1{,}0241}\le \frac{3^B2^h r}{2^L m}\le1{,}0241.
\]
Por (1), \(j=L-h-a\) es positivo y, escribiendo \(M=2^jm\),
\[
                             61M/64<r<M.                           \tag{3}
\]
Otro uso de la comparación, sin (1), es la separación de fechas.
Si \(35/36\le r/m\le36/35\), en tramos con ese control del producto,
y el exceso de peso \(B\ge0\), hay igualdad de pesos y de fechas o
\(B\ge12,\ L\ge h+19\). Basta contrastar \(2^{L-h}\) y \(3^B\)
dentro del factor \(368676/350000\).
[BandasPrecio](lean/BandasPrecio.lean) trata también \(L<h\).

### Cómo se eligen los exponentes

[F4-98](evidencia/98.csv) recorre \(1\le B\le72000\). El primer par
es \((277,439)\). Desde un par de (1), sumar \((665,1054)\) si
\(10^6 3^B\le1024254\,2^a\), y \((13606,21565)\) en otro caso.
La ventana se conserva porque
\[
 1<3^{665}/2^{1054}\le 1024300/1024254,\qquad
 1024100/1024254\le3^{13606}/2^{21565}<1 .
\]
[PasosFase](lean/PasosFase.lean) demuestra la continuación indefinida
y el límite superior del salto con aritmética de naturales.

## Suma de falsos positivos

Contar una casilla a lo sumo una vez en el panel y admitir sobreconteo
al mayorar. Para \(r=2u+1\), [PanelAfin.sola](lean/PanelAfin.lean)
acota la suma de las marcas de ese centro sobre **todas** las filas por
\[
                       \frac{(m+3)^2 N}{(2u+3)(2u+5)} .           \tag{4}
\]
El centro determina \(B\). Las distintas citas de ese centro conservan
\(L-h\), de modo que las columnas se cuentan en una misma progresión.
No se multiplican probabilidades de fechas diferentes.

* Sumando (4) sobre \(K\le u<K+n\) resulta
  \(n(m+3)^2N/((2K+3)(2(K+n)+3))\) por telescopaje. Usar
  \(K=\lfloor61M/128\rfloor,\ K+n=M/2\). Para \(M\ge4096\) se
  obtiene \(5(m+3)^2N/(201M)\) como cota por banda. Para \(j>d\)
  suman a lo sumo \(5(m+3)^2N/(201\cdot 2^d m)\).
  Con \(d=0\) basta para F4-99. [SumaBandas](lean/SumaBandas.lean).
* Para \(1\le j\le16\) se puede exigir más. Tomar \(k=62+j\).
  Como \(L\ge w_L(r)\ge B\ge78\), toda marca satisface, para
  \(1\le i\le k\),
  \[
                 10000\cdot2^i\le10241\cdot2^j3^{w_i(r)} .       \tag{5}
  \]
  En efecto, \(T^i r\ge m\), se aplica `Altos` al prefijo y \(r<M\).
* Sea \(N_j\) la cantidad de palabras de \(k\) paridades con primer
  bit impar que cumplen (5) en todo prefijo. Al leer el primer impar
  quedan \(k-1\) bits. Con \(q\) bits restantes y \(w\) impares
  acumulados hay que exigir \(10000\cdot2^{62}\le10241\cdot3^w2^q\).
  Al fallar se devuelve cero, al completar se devuelve uno, y en otro
  caso se suman los dos hijos de pesos \(w\) y \(w+1\).
  [PalabrasAltas](lean/PalabrasAltas.lean) demuestra que cada bloque
  de \(2^{k-1}\) impares consecutivos admite \(N_j\) orígenes antes
  de contrastar las demás condiciones del panel.
* Cubrir (3) con bloques a partir del impar
  \(2\lfloor(61M+64)/128\rfloor+1\).
  [CosteAltas](lean/CosteAltas.lean) comprueba que bastan
  \(q=\lfloor3m/2^{68}\rfloor+1\le25m/2^{71}\) bloques en cada banda.
  Sustituir el denominador de (4) por \((61M/64)^2\) como minorante.

Si \(C\) cuenta las casillas favorables, queda
\[
 C\le \frac{(m+3)^2N}{m}
 \left(\sum_{j=1}^{16}\frac{200N_j}{3721\cdot2^{62+2j}}
       +\frac{5}{201\cdot2^{16}}\right)\le\frac{mN}{2000}.
\]
El paréntesis vale aproximadamente \(0{,}0004930598244\).
[SumaAltas.tabla](lean/SumaAltas.lean) lo acota por \(1/2020\)
con `decide +kernel`. La tabla no es una hipótesis externa.
F4-100 la contrasta por dos caminos adicionales, propagando los vivos
o restando los descendientes de los primeros fallos. Ambos se cotejan
con la dinámica literal en longitudes de 1 a 15.
[Fracciones y palabras](evidencia/100.csv). Finalmente
\(2C\le mN/1000\le\#S\cdot N\), incompatible con la mayoría estricta.

## Reproducción

```sh
cd depuracion/fase4_20261218
bash control/comprobarProducto.sh bandas
bash control/comprobarProducto.sh formal
```

Para `formal` se necesita `LEAN_PATH` con los objetos locales de fase 3,
los módulos externos y sus bibliotecas, como en
[Fecha común](FECHA_COMUN.md#reproducción).
Se cotejan las [19 consultas de axiomas](evidencia/bandasAxiomas.txt)
de los siete módulos con Lean 4.35.0-rc2.
`Altos` se justifica en [Producto](PRODUCTO.md) por escrito y con
dos cálculos externos a Lean. `Base` es un dato publicado y sólo aparece
en la reducción global bajo el corte elegido.
