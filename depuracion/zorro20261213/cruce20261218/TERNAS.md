# Primera fusión de una terna

[Parejas](PAREJAS.md) · [Listas crecientes](LISTAS.md) · [Bloques](BLOQUES.md)

Para tres partículas fijas \(p,q,r\) del [lector común](PAREJAS.md)
sea \(S_3(k)\) la fracción de palabras de k bits en que los tres estados
siguen distintos dos a dos. Los estados se comparan después de consumir
los mismos k bits bajos. Se demuestra

\[
 \sum_{k\ge0} S_3(k)<\infty,\qquad
 S_3(k)\le A(p,q,r)(1+k)^{-1001/1000}.
\]

Es la media finita del tiempo hasta que **alguna** pareja coincida en
sus dos coordenadas. La pareja puede variar con la palabra. Al quedar
dos estados, la media del tiempo adicional para su fusión, desde dos
estados distintos fijados, es infinita. No se requiere independencia
entre los tres recorridos.

## Una cantidad que baja cuando los niveles son diferentes

Ordenar por nivel. Sean \(a,b\) las diferencias sucesivas, \(c=a+b\).
Para una pareja de niveles ordenados \(i,i+k\) y bases \(z,y\), su
desplazamiento es \(d=y-3^k z\). Construimos dos correcciones enteras
\(E(k,d)\) y \(U(k,d)\) para el cuadrado del desnivel. La notación
\(E_{12},E_{23},U_{13}\) indica los pares en este orden.

\[
 G=564ab+3(E_{12}+E_{23})+94U_{13}\ge0.
\]

Para \(k>0\), al tomar los dos hijos, la suma de `lenta` \(=E-94k^2\)
más 64 es a lo sumo el doble del valor inicial. Para `rapida`
\(=U+3k^2\), la suma de los hijos es a lo sumo el doble del valor
inicial más 4. Si \(a,b>0\) el orden se mantiene en sentido débil.
El área G es tres veces la suma de los dos términos lentos adyacentes
más 94 veces el término rápido extremo. El descenso medio es al menos
\((3\cdot128-94\cdot4)/2=4\).

La corrección E incluye el crédito de espera del lector de Banthia,
una reserva por las valuaciones de las diferencias pares y una tabla
de cuatro esperas para las impares. La tabla usa
\(A\equiv1\bmod8,\ d\equiv1\bmod2\), ambos módulo 1024.
Se reduce a 65.536 casillas con máximo 150. Las fórmulas y el paso de
esa tabla a desplazamientos con cualquier signo están en
[Valuaciones](lean/Valuaciones.lean), [CuatroEsperas](lean/CuatroEsperas.lean),
[ReduccionEspera](lean/ReduccionEspera.lean), [RetornoPar](lean/RetornoPar.lean),
[DosPrecios](lean/DosPrecios.lean) y [CambioDoble](lean/CambioDoble.lean).

## Cómo pagar los empates

Si dos niveles empatan, las partículas aún pueden ser distintas.
Tras reordenar, el aumento de G está acotado por \(6100(c+1)\)
en cada hijo. El pago que sigue se calcula sobre los tres pares,
incluidos los que no empatan.

Usar \(g\) para el desnivel de una pareja, H para su crédito,
\(Z=\sqrt{v_x(p)}+\sqrt{v_x(q)}\) con
\(v_x(p)=p_2-3^{p_1}x\ge0\). Se puede empezar en \(x=0\).
El lector actualiza ese punto de referencia junto con el bit común.
Con \(J=5120\), \(T_0=10^9 2^J\), poner

\[
 F_{s,t}=10^{10}(1-t^g)+8s^g H+s^g Z+
 T_0\sum_{j<J}S_j(p,q),\qquad W_s=s^g(1+0{,}01Z).
\]

Para las dos escalas \((0{,}99,0{,}994)\) y
\((0{,}994,0{,}996)\), el promedio del fondo F de los dos hijos más
\(W_s\) es a lo sumo el fondo anterior cuando las partículas son
distintas. Llamar \(F_1,F_2\) a estos fondos,
\(C_0=10^{10}+T_0J\), \(A_0=10^{10}+T_0J2^J\) y
\(D=\sum_{\rm pares}g=2c\).
El segundo fondo compensa la variación del multiplicador \(D+1\)
en el primero. La suma

\[
 P=\sum_{\rm pares}\big((D+1)F_1+(6A_0+3C_0)F_2\big)
\]

desciende en promedio al menos \((D+1)\sum W_{0,99}\) mientras
las tres partículas siguen distintas. En empate uno de los pagos
es al menos 1. Por inducción sobre el horizonte, reordenando cuando
hace falta, queda \(4\sum_{k<n}S_3(k)\le G+6104P\).

- [Area](lean/Area.lean), [AreaEmpate](lean/AreaEmpate.lean),
  [Descuentos](lean/Descuentos.lean), [SaldoPar](lean/SaldoPar.lean),
  [Anticipo](lean/Anticipo.lean) y [Oscilacion](lean/Oscilacion.lean).
- [PagoComun](lean/PagoComun.lean), [Tercera](lean/Tercera.lean),
  [OrdenTerna](lean/OrdenTerna.lean) y
  [FusionTerna](lean/FusionTerna.lean), teorema `media_finita`.

## De la media finita a una potencia

Para el exponente explícito se refuerza el coste inicial y se añade
\(0{,}025\sum g^4/t\) en una fecha desplazada \(t\) suficientemente
grande. Se cobra el factor \(1+0{,}001/t\) por paso.
La potencia mil del producto hasta \(n\) domina a \(n\). La corrección
de cuarto grado absorbe el cambio de factor. Esto da `Listas.exponente`
con una constante grande dependiente de la terna.

[TresCostes](lean/TresCostes.lean), [CostoInicial](lean/CostoInicial.lean),
[Interes](lean/Interes.lean), [TernaMovil](lean/TernaMovil.lean),
[Intercambio](lean/Intercambio.lean) y [MilUno](lean/MilUno.lean).

## Para los enteros del laboratorio

Dado \(m>0\) entero fijo, observar \(k=\lfloor\log_2 x\rfloor\)
dividido por m con cociente entero. Cada octava de parámetros usa un
número entero de períodos binarios y cada k aparece m veces. La suma de
\(1/x\) sobre los fallos es finita. Para una lista finita fija se suman
las excepciones de sus ternas. Quedan **a lo sumo dos estados** salvo
ese conjunto. Si una pareja de la lista pertenece de verdad a dos
componentes distintas, la partición en dos familias obtenida en ese
corte coincide en toda la lista con la relación de compartir componente.
Esto explica el requisito añadido para el retiro en la fila 19.

[BloquesBits](lean/BloquesBits.lean), [TernasFisicas](lean/TernasFisicas.lean),
[SoloDos](lean/SoloDos.lean), [BandaCorta](lean/BandaCorta.lean)
y [FilaTerna](lean/FilaTerna.lean).

## Cotejo independiente

[El control](control/particulas.py) expande la tabla por multiplicidades
y calcula la reserva con la fórmula de Legendre. Encontró 1.024 máximos.
Comprobó el descenso del área en 28.812 ternas estrictas y el límite
del salto en 10.899 ternas con empate. Los estados iniciales de la
tabla de palabras se numeran desde cero en el orden
\((0,0),(0,1),(0,2),(1,2),(1,1),(3,10)\).
Por ejemplo, `terna012` consigna las palabras de \(x,x+1,x+2\) que aún
dejan tres estados. A los 15 bits son 8.789 sobre 32.768.

```bash
python3 -B -I control/particulas.py --niveles 8 --ancho 7 --vecinos-bits 1 --hasta 15
python3 -B -I control/particulas.py --niveles 8 --ancho 7 --vecinos-bits 3 --hasta 13
```

[Salida con dos vecinos](evidencia/particulas1.txt) ·
[Salida con ocho vecinos](evidencia/particulas.txt).
Las muestras validan identidades y recuentos finitos. Las dos
afirmaciones asintóticas se apoyan en las demostraciones en Lean.
