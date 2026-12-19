# Pasos y restos que dependen del tamaño de muestra

[Muestra libre por bloque](MUESTRAS.md) · [Retiro hasta X](RETIRO_FINITO.md) · [Ley](LEY.md)

Se cuentan \(z_i=Mi+b\), \(0\le i<N\), \(M>0,\ b\ge0\), con
M y b elegidos para la muestra completa. Se admite \(b\ge M\).
Escribir \(\ell N=\lfloor\log_2 N\rfloor\) y
\(P_N(F;M,b)=N^{-1}\#\{i<N:F(z_i)\}\).

## Qué se obtiene

Para F conservada bajo T desde un umbral fijo y con densidad común
\(\pi\) en progresiones fijas se obtiene

\[
 \forall\varepsilon>0\ \exists L\in\mathbb N_{>0}\ 
 \forall N\text{ suficientemente grande}\ 
 \forall M,b\le2^{\lfloor\ell N/L\rfloor},\ M>0,\qquad
 |P_N(F;M,b)-\pi|<\varepsilon .
\]

Se conserva el límite en particular si \(M,b\) crecen como máximo
\(N^{o(1)}\). Para cada cota estricta de visitas se puede elegir un
solo L y conservarla para todos esos pasos y restos. Por ejemplo, tanto
la proporción de visitas bajo \(2^{640}\) como la de orígenes reunidos
con un mínimo de la lista correspondiente superan el 99,9842924 %
para esas muestras suficientemente largas.

El [lector largo](VELOCIDAD.md) converge en variación total en este
régimen, con error uniforme en la pregunta acerca del mínimo.
El lector corto da vacío con frecuencia que tiende a uno.
Además existen \(\delta>0,\ L>0,\ N_0\) comunes a los **6.800**
padres. Para \(N\ge N_0\) en el rango indicado, la frecuencia de
respuestas del lector largo con resto r módulo 589824 es menor que
\(\delta\) si el padre está retirado y mayor que \(3\delta\) si
queda un mínimo. Se usa que las cargas positivas de una lista finita
están separadas de cero. Estos tres parámetros son existenciales.

[LimiteLargo](lean/LimiteLargo.lean), [TechoLargo](lean/TechoLargo.lean),
[TodasLargas](lean/TodasLargas.lean), [PadresLargos](lean/PadresLargos.lean).

## Por qué funciona el traslado

Usar el [lector común](PAREJAS.md) y \(T(x)=(3x+1)/2\) en impares,
\(x/2\) en pares. Para \(n\ge1\) admitir
\(M=2^j3^a w\) con \(w\) impar, \(w,b\le2^n,\ j+a\le n\).
Esto incluye \(0<M\le2^n\) tomando \(a=0\).

- La partícula \(p=(w_j(b)+a,T^j b)\) representa \(T^j z_i\) con
  parámetro \(wi\). Aquí \(w_j\) es el número de impares de las j
  primeras entradas. Fijar \(f=2p_1,\ W=2^f w\). Para \(0\le r<W\)
  y \(u=Wi+r\), la partícula \(q_r=(w_f(r),T^f r)\) representa
  \(T^f u\) con el mismo parámetro.
- La elección de f centra el desnivel. Cada peso tiene la
  multiplicidad binomial correspondiente repetida w veces y
  \(\sum_{r<W}(p_1-(q_r)_1)^2=fW/4\le nW/2\).
- Con \(k=256n+m^2,\ m\ge1\) y \(K=231\cdot2^{5200}\) se obtiene
  \(m\sum_{r<W}S_k(p,q_r)\le K\sqrt n\,W\).
  Se usa la contracción del tamaño durante \(256n\) pasos, el segundo
  momento del desnivel, la cota de parejas en los cuadrados y la
  desigualdad \(2\sqrt n\,g\le n+g^2\).
  Para contar sobre i, w impar permuta cada período. Completar el
  último período cuesta como máximo un factor dos si \(N\ge2^k\).

[ParLargo](lean/ParLargo.lean), [VarianzaPeso](lean/VarianzaPeso.lean),
[CostoPar](lean/CostoPar.lean), [Referencia](lean/Referencia.lean),
[FechaPar](lean/FechaPar.lean) y [PrecioPar](lean/PrecioPar.lean).

### La desigualdad finita

`Nexo C u z` exige que exista \(d\ge0\) con

\[
 2^{Cd}\le\min(u,z),\qquad \max(u,z)\le2^d\min(u,z),\qquad
 T^i u=T^j z\quad\text{para algunos }i,j\le d.
\]

En estas fórmulas C es un entero de control. Suponer que \(U(u)\)
implica \(V(z)\) en todo enlace así. Para \(C\ge1\),
\(d=k+4n,\ 2^{2Cd}\le N\), se demuestra

\[
 P_{WN}(U;1,0)\le P_N(V;M,b)+2^{-Cd}+\frac{2K\sqrt n}{m}.
\]

La comparación descuenta \(i<2^{Cd}\) y los dos estados que siguen
distintos. Para F conservada desde \(M_0\) sirve \(C=\ell M_0+2\).
Para pasar al límite se toma \(n=\lfloor\ell N/L\rfloor\),
\(m=\lfloor\sqrt{\lfloor\ell N/(4C)\rfloor}\rfloor\). Se agranda L
primero en función de la tolerancia. Para el lector se trasladan los
perfiles clásicos, pagando hasta \(2d\) de diferencia de relojes y
hasta \(d\ln2\) de diferencia en los logaritmos iniciales.

[ErrorPar](lean/ErrorPar.lean), [ProgresionLarga](lean/ProgresionLarga.lean),
[NexoReloj](lean/NexoReloj.lean) y [NexoPerfil](lean/NexoPerfil.lean).

## Versión efectiva y coste de la primera entrada

Si \(H\ge1\) entero y \(X\le H\,\#\{i<X:U(i)\}\) para todo \(X\ge N\),
queda \(N\le2H\,\#\{i<N:V(Mi+b)\}\) bajo `Hasta C H N M b`.
Esto exige \(N,M>0\) y algún \(n\ge1\) con
\(M,b\le2^n,\ 10C(2^{5211}H)^2 n\le\ell N\).
Basta \((2\max(M,b))^{10C(2^{5211}H)^2}\le N\).
Se eligió \(m=2^{5211}H(\lfloor\sqrt n\rfloor+1)\) para que las
pérdidas totales queden bajo \(1/(2H)\).

Una aplicación utiliza `Ceiling.fast_landing` de Banthia.
Para \(0<a\le B<2a,\ 3\nmid a\), pedir que la primera entrada
clásica en \([1,B]\) sea a en como máximo
\(\lfloor10{,}42819\ln(z/a)\rfloor\) pasos. El parámetro anterior
al traslado es 10,42818. Sirve \(C=\ell B+2000001\).
Los umbrales iniciales usados en [PrimeraLarga](lean/PrimeraLarga.lean)
son \(N\ge 2^{4269617743}22a,\ H=2^{3746232315}22a\), además de `Hasta`.
La serie de mejoras con un árbol propio se presenta en [Tronco](TRONCO.md)
y en [Retiro hasta X](RETIRO_FINITO.md).

El primer test finito con esos umbrales iniciales usa \(B=2X\) para
fijar el presupuesto común y \(H=2^{3746232315}44X\).
Exige además \(4H\,2^{4X}\le N\). Cada mínimo \(m\le X\) aportaría
al menos \(N/(4H)\) respuestas m del lector largo. Obtener menos para
un residuo basta para retirarlo hasta X. La versión con las tablas
más ajustadas y la del lector de dos pasos tienen otros presupuestos.

[ExponenteExplicito](lean/ExponenteExplicito.lean),
[TrasladoFinito](lean/TrasladoFinito.lean), [AlturaReloj](lean/AlturaReloj.lean),
[UnidadCorta](lean/UnidadCorta.lean), [MuestraFinita](lean/MuestraFinita.lean)
y [LecturaFinita](lean/LecturaFinita.lean).

## Dos plazos simultáneos en la misma progresión

Sea \(v=\ln(4/3)/3\). Tomar las dos pruebas de [Directa](DIRECTA.md)
con coeficientes no negativos \(\alpha,\beta\) en los pasos clásicos
y acelerados, respectivamente. [LimitesComunes](lean/LimitesComunes.lean)
amplía los límites de Banthia al mismo rango móvil de \(M,b\) del inicio
de esta nota.

* Si \(v\alpha>1\) y \(3v\beta>1\), la proporción que cumple ambas
  pruebas tiende a \(\operatorname{atomo}(1)\). Están incluidos los
  coeficientes \(10{,}42818\) y \(3{,}47606\).
* Si \(v\alpha<1\) o \(3v\beta<1\), tiende a cero.

Las desigualdades dejan fuera los casos de frontera donde sólo se
alcanza la igualdad crítica y la otra prueba tampoco está por debajo.
[Un paso común](lean/PasoComun.lean) y [DoblePlazo](lean/DoblePlazo.lean)
acotan la diferencia de los primeros relojes de dos orígenes unidos
por la comparación. El coste de la cita en T se duplica como máximo en
el clásico y se conserva como tope en el acelerado. [PlazoVariable](lean/PlazoVariable.lean)
traslada la concentración con una holgura fija arbitraria.

La versión efectiva parte de \(X\le H A(X)\) para \(X\ge512\),
con \(A\) la [cuenta de la banda](CUENTA.md), \(H\ge1\). Si
\(N\ge512\) y `Hasta (freno 1) H N M b` de [Retiro finito](RETIRO_FINITO.md),
el número de aciertos con plazos \(10{,}42819,\ 3{,}47607\) multiplicado
por \(2H\) alcanza \(N\). La [inyección directa](DIRECTA.md) conserva
los dos plazos iniciales bajo otras condiciones.

## Control independiente

```bash
python3 -B -I control/progresiones.py --bits 5 --salto 8 --objetivo 10 \
    --cantidad 4096 --anchos 1 2 3 4 8 16 --limite 1024
```

[Control](control/progresiones.py) · [Datos](evidencia/progresiones.txt).
Se comprobaron 96 identidades de dispersión, 1.048.320 elevaciones
de referencia y 9.216 comparaciones de borde, incluidas 728 uves
trasladadas con un reloj corto de ocho bits. Los ejemplos comprueban
las identidades de traslado. El coste asintótico se prueba por separado
con el reloj largo de la demostración.
