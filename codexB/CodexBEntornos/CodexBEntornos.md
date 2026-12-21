# Codex B · Una cota común en toda precisión ternaria suficientemente alta

[Árbol común de F4-266](../../depuracion/fase4_20261218/ARBOL_COMUN.md) ·
[Centros de F4-314](../../depuracion/fase4_20261218/CIMAS_PRECIO.md) ·
[Mínimos de F4-319](../../depuracion/fase4_20261218/PRIMER_GLOBAL.md)

Raíz → cada padre \(r+589824t\) → \(t=t_0+3^{u-2}q\) con el
[representante de F4-118](../../depuracion/fase4_20261218/evidencia/118.csv).
Se conservan los 16 bits de partida y se fijan \(u-2\) tritos de t.
En los tritos restantes de q se toma medida de Haar de masa uno.

**Resultado**. Para cada u suficientemente grande, la medida de q
que sirve a la vez para conservar las bandas libres a toda precisión
en los 6800 representantes es mayor que **0,999999996452577**.
Esto incluye todas esas precisiones, sin tener que elegir una
subsucesión de u. El conjunto de q se puede elegir de nuevo en cada u.
El [árbol común](../../depuracion/fase4_20261218/ARBOL_COMUN.md#f4-266-del-lema-al-árbol-y-a-las-frecuencias)
puede entonces conservar medida mayor que 0,999999996 reservando
menos de \(4\cdot10^{-10}\) para sus prolongaciones.

El cálculo usa como **dato externo** la verificación de que todos los
positivos menores que \(2^{71}\) llegan a 1, publicada por
[David Bařina, 2025, §6](https://link.springer.com/article/10.1007/s11227-025-07337-0)
y consignada en la [página del proyecto](https://pcbarina.fit.vutbr.cz/).
No la reproduje en el HP. La fórmula se puede usar con cualquier
límite comprobado. Con la sola verificación local de F4-317 se obtiene
para el padre 27 pérdida menor que \(13,128\) por mil millones.

Son tritos de una subfamilia alrededor de cada representante. Una banda
libre señala la dificultad para reunir por esas rutas. Esta fracción
no se suma a las casillas que ya tienen socio en 373 bits y 14 tritos.
Tampoco sustituye el cálculo específico del nivel \(u=373\) de F4-266.

## 1. Fórmula general

**Prueba escrita**. Se usa \(Tz=z/2\) en par y \((3z+1)/2\) en impar,
también después de 1. Partir de x positivo a la fecha j, con
\(Z=T^jx>2,\ W=w_j(x),\ 3^W>2^j,\ A=2^j(Z+1)/3^W\).
Suponer \(S_\infty\) en ese entero. Esta condición de F4-314 prohíbe
todo pase a una banda \(I_h(Z)\) a cualquier precisión. Sea
\(\mu_u\) la fracción de tritos de q que conserva \(S_\infty\)
en \(x+2^j3^u q\). Cada exclusión se decide en un prefijo finito.
Los u son tritos absolutos, con \(u\ge 1\).

Sean B un límite verificado de convergencia estricto, D cualquier
cota común para entrar en \(\{1,2\}\) desde \(1\le z<B\) y
\(1\le K<B\). Si \(u+W\ge K+D\), entonces
\[
  1-\mu_u\ \le\ A^2 C(B,K),\qquad
  C(B,K)=\frac{9(B-K)N_1+16N_2}{12(B-K)^2\,2^{2K}}.             \tag{1}
\]
Los enteros \(N_1,N_2\) sólo requieren los K bits siguientes de un
visitante. Para toda palabra de K paridades con primera letra impar
sea \(m=\min_{0\le i\le K}3^{w_i}/2^i\) y \(g=2^K m\), entero.
Se toma \(N_s=\sum g^s\) sobre esas palabras. No se divide por
\(2^{K-1}\). La potencia de dos de (1) ya contiene la normalización.

D existe por finitud de la verificación. En la aplicación externa
no se ha calculado D. Para \(B=2788009001\), [F4-317](../../depuracion/fase4_20261218/PRIMER_GLOBAL.md#f4-317-agotar-el-reloj-del-visitante)
acredita descenso en 448 pasos o menos para \(2\le z<B\), combinando
el margen con la revisión de los pequeños. Basta \(D=448B\) por descenso
repetido. Es una cota deliberadamente amplia.

## 2. Cortar la inversión y conservar los primeros K pasos

Como en F4-314, una exclusión posterior a u se corta en sentido
inverso al consumir exactamente \(W+h+u\) impares por primera vez.
El centro y es positivo e impar, \(p=w_d(y)=W+h+u\), y
\[
 T^dy=3^h(Z+1)-e,\quad 1\le e\le 2^h,\qquad
 \lambda_d=2^{d-j}/3^u>1,\quad y<A\lambda_d.
\]
El corte en impar da un centro impar porque se retira un múltiplo
de \(2^d\) y \(d\ge p>0\). El traslado está en
[CentroCima](../../depuracion/fase4_20261218/lean/CentroCima.lean).
Para cada d e y hay un solo h posible. La masa de las exclusiones
atribuidas al centro es a lo sumo \(\lambda_d^{-2}\) por la parada
inversa de F4-314. En efecto, la legalidad de una palabra de l pasos
con i impares cuesta \(3^{-i}\) y, al multiplicar por el cuadrado de
la ganancia, da \((3/4)^i(1/4)^{l-i}\). Las primeras superaciones
forman un conjunto sin prefijos comunes en sentido de inclusión.
Basta una suma de cotas. No se presupone independencia.

Por \(d\ge W+u\), la entrada en \(\{1,2\}\) sería anterior al
destino si algún \(T^i y\) con \(0\le i\le K\) bajara de B.
Pero el destino vale al menos Z. Luego esos K pasos se mantienen
a altura al menos B. En la fecha i del mínimo m de la pendiente,
\[
        B\le T^i y\le m y+i\le m y+K.
\]
En efecto, cada aporte aditivo de un paso impar anterior a i
se multiplica por un cociente de ganancias que deja su valor final
a lo sumo uno. La inducción exacta y el uso de D están
[demostrados en Lean](CodexBMinimo.lean) para cualquier B,D con
esa propiedad. Queda la ventana
\[
                (B-K)/m\le y<A\lambda_d.                    \tag{2}
\]

## 3. Suma por una sola palabra

Toda palabra fija una clase módulo \(2^K\) por la correspondencia
entre paridades y bits. Poner \(a=Am,\ b=B-K,\ p'=1/(m2^K)\).
En (2) caben a lo sumo \(p'(a\lambda_d-b)+1\) enteros de la clase
si \(a\lambda_d>b\). Antes de eso el intervalo es vacío.

Sea t el inverso del primer \(\lambda_d\) con \(a\lambda_d>b\).
Los siguientes inversos son \(t/2,t/4,\ldots\). La suma del número
acotado de centros por el precio inverso al cuadrado vale
\[
   2p'at-\tfrac43p'bt^2+\tfrac43t^2
     \le \frac{3p'a^2}{4b}+\frac{4a^2}{3b^2}
     = \frac{3A^2 m}{4b\,2^K}+\frac{4A^2m^2}{3b^2}.
\]
La primera cota se obtiene completando el cuadrado y aplicando
\(bt\le a\) al último término. [Lean](CodexBPrecio.lean)
comprueba el telescopado y la cota de toda suma finita. El paso al
límite es por monotonía. Sumar la última expresión sobre las
palabras impares da (1).

## 4. Resultados y controles

**Recuento exacto externo**. A K=68 y \(B=2^{71}\), la suma de
los 6800 cuadrados de A de las filas iniciales es
\(334965515543535034347510824960/205891132094649\).
Se aplica la cota de la unión, incluso con dependencia completa.
Para los [mínimos con S](../../depuracion/fase4_20261218/evidencia/primerGlobal/bandas.csv)
se usa la misma fórmula con cada propio j. En t corresponden a
\(j-16\) bits y \(u-2\) tritos fijos.

Origen | j | Pérdida menor que, por mil millones
---:|---:|---:
6800 a la vez | 16 | 3,547423
1200991791 | 389 | 3145,071616
1200991791 | 396 | 3145,071617
1827397567 | 430 | 7281,427747
2788008987 | 440 | 16948,793902

Se cotejaron 46596 filas entre K=1 y K=76. El
[avance](CodexBMarcha.py) retiene la fecha y el peso del mínimo.
[La otra vía](CodexBVuelta.py) parte por la fecha única de ese
mínimo, con unicidad por independencia de las potencias de 2 y 3.
Antes de ella se invierte el orden de las letras y se exige que el
producto de cada prefijo sea menor que uno. La última letra leída
al revés es impar. Después se exige producto mayor que uno. Si el
mínimo se da al empezar, este último requisito ya fuerza el primer
impar. Se cotejan además los enteros físicos para K hasta 16.
El [cálculo de las cotas](CodexBEntornos.py) usa enteros y fracciones.
[Resultados](CodexBEntornos.txt) y [huella de la tabla](CodexBHuella.txt).

Los dos lemas de estimación están formalizados. La correspondencia
de centros con masa excluida, la aplicación a la verificación de
convergencia y el balance de las 6800 filas son argumentos escritos
y cálculo externo. [Axiomas y versiones](CodexBLean.txt).

## Repetición en el HP

[Control formal](CodexBFormal.py) y [control de las sumas](CodexBRepetir.sh).

```bash
lab="$HOME/lab_A"
d="$lab/codexB/CodexBEntornos"
w=$(mktemp -d "$HOME/trabajoB/entornosB.XXXXXXXX")
python3 -B -I "$d/CodexBFormal.py" --laboratorio "$lab" --mathlib "$HOME/trabajoB/mathlib" --temporal "$w"
bash "$d/CodexBRepetir.sh" "$lab" "$w/datos"
```
