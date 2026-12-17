# Ratón, Leonas, Cigarras y Vicuñas · Inicio explícito con un solo corte

17 de diciembre de 2026 · C192, B183 y A182 · [Equilibrio asintótico](CAIDA_MARCAS.md) · [Evidencia](evidencia_margenes_caida.txt)

Para **todo entero X≥2^8388608** hay más de **X^0,8539** orígenes distintos 1<m≤X desde los que cualquier camino de las cuatro bajadas y sus inversas a un menor exige superar X^1,12, aunque la primera caída estricta en T ocurre **antes de X^0,2101 pasos**. Usar T(x)=x/2 en pares y (3x+1)/2 en impares positivos, prolongado tras 1.

Se da una prueba escrita con comparadores y márgenes lineales en [Lean](MargenesCaida.lean). La [transferencia finita](CaidaMarcas.lean) y la [inyectividad del ascenso](AlturaMarcas.lean) también están en Lean. El conteo de palabras buenas, las desigualdades de entropía a partir de los comparadores y su ensamblaje siguen siendo escritos. La [versión anterior](EXCURSION_MARCAS.md) comienza antes, con exponentes 0,85 y 0,215.

## Parámetros y primer evento

Poner h=⌊log₂ X⌋, M=⌊X^(28/25)⌋, p=log₃ 2 y

    i=⌊39h/100⌋,   k=h−i−3,   r=⌈log₃(8·2ⁱM/X)⌉,
    l=⌈2011k/5000⌉,   L=⌊89887h/100000⌋,   Y=2^L−1.

Se tiene 0,630928<p<0,63093 y log₂ 3<1,58497 por las comparaciones con 971/1539 y 665/1054. Como 2^(1,12h−1)≤M≤2^(1,12(h+1)) y M/X≤X^0,12,

    0,630928(i+1+0,12h) ≤ r ≤ 0,63093(i+4+0,12h)+1.

Por MargenesCaida.corte se cumple

    3/4 ≤ (r−84)/(i−84) ≤ 165013/200000,
    2011/5000 ≤ l/k ≤ 1/2,
    6+1,12(h+1)+1,58497l < k+L.

Realizar las h−1 paridades desde x en [2^(h−1),2ʰ). Usar el [ascenso inyectivo](ALTURA_MARCAS.md) de longitud i, seguido de los bits 01 y luego de una palabra arbitraria de k bits con l unos. Las condiciones de prefijos y sufijos del ascenso dejan al menos la mitad de los centros, por la cota explícita 402/4096 para la pérdida. El valor y=Tⁱ(x) cumple 2M<y<48M por x>X/4 y x+9<2X. Así el primer evento ocurre en i y determina la marca z en i+2, con M<z<37M. Los orígenes de esta familia tienen marcas distintas. Basta un solo corte, por lo que se permite cualquier orden del tramo final.

Al término de la palabra,

    Tᵏ(z) < 3^l(z+2ᵏ)/2ᵏ < 64M·3^l/2ᵏ < 2^L.

Se obtiene el regreso a Y desde la marca.

## Cantidad inicial

Hay al menos binom(i−84,r−84)binom(k,l)/2 marcas. Para 0<w<n se tiene binom(n,w)≥2^(n H₂(w/n))/(n+1), pues w es moda en la binomial de parámetro w/n. Por monotonía hacia el centro y por los comparadores enteros MargenesCaida.sube y baja, las dos entropías superan 0,66887 y 0,97222 respectivamente.

Sea H=⌊log₂ h⌋+1. Entonces h+1≤2^H y 8388608 H≤24h. En efecto si 2^(23+t)≤h<2^(24+t), basta 24+t≤24·2^t. Denotar por B=2^(0,8539h) la escala de cantidad. MargenesCaida.cuenta da

    0,66887(i−84)+0,97222k > 0,8539h+2H+4.

Por tanto, aun después de dividir por 2(h+1)², la cantidad de marcas supera 8B.

## Descartes con exponentes racionales

Usar β₀=0,94996 y R=12/7. El comparador MargenesCaida.costo prueba

    (1+R)^j/R^⌊pj⌋ ≤ 2·2^(β₀ j).

En efecto, p>78866/125000 y β₀=118745/125000. El redondeo cuesta un factor R<2. El [argumento de las capas](ESPERA_MARCAS.md) da entonces A(L)≤2(L+1)·2^(β₀L) y D(W,⌊pW⌋)≤6(W+1)·2^(β₀W). Tomar

    W=⌈28(h+1)/25⌉+3,    e=⌊2101h/10000⌋−1,    n=2^e.

Se cumplen 9(M+1)≤2·2^W, 25W≤28h+150 y W≤2h. Concretamente M+1≤(3/2)·2^(28(h+1)/25) y 9·3/2<16. Por MargenesCaida.perdidas,

    β₀L+H+2 < 0,8539h,
    2L+2 < ⌊1,12h⌋+⌊0,8539h⌋,
    β₀W+H+6 < 0,8539h+e,     2H+6<e.

El número de mínimos ≤Y es a lo sumo A(L)+2·4^L/M<B, pues cada sumando es menor que B/2 y M≥2^⌊1,12h⌋. El borde 3W²+W(W+1) es inferior a n/2. El número de índices cuyos mínimos esperan al menos n+W hasta su primer evento es a lo sumo 2D/n<B pues 12(W+1)≤24·2^H.

Quedan más de 6B mínimos distintos mayores que Y, más que X^0,8539. La [transferencia](CAIDA_MARCAS.md) asegura una caída estricta antes de n+W+2+h≤2n≤X^0,2101. Cada uno exige superar M en cualquier ruta de la red a un menor, lo que por integridad prueba la afirmación.

## Bordes

    python3 -B control_margenes_caida.py --anchos 131072 4194304 8388607 8388608 8388609 16777215 16777216 1099511627776

El [control](control_margenes_caida.py) contrasta por fracciones los cinco márgenes. En h=8388608 el margen de cantidad, descontados los dos denominadores y cuatro bits, es 2,18087 bits. En h=4194304 ese margen es negativo. El inicio declarado es suficiente y no se reclama que sea mínimo.

Con el [centro libre entre dos barreras](CAIDA_DOBLE.md) el inicio se reduce a X≥2^4194304 para los mismos exponentes.
