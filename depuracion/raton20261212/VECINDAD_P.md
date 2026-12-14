# Cuándo se puede trasladar una reunión a los vecinos

[Comparar alturas](COMPARAR_ALTURAS.md) · [Vértices por progresiones](VERTICE_MERSENNE.md) · [Control](control_vecindad.py) · [Evidencia](evidencia_vecindad.txt)

[Cotas exactas y criterio de margen acotado](MARGEN_SEPARACION.md)

## Una decisión local con dos relojes

Usamos T(n)=n/2 para los pares y (3n+1)/2 para los impares positivos, incluso después de llegar a 1. R(x)=9x+2. Escribimos sᵢ(x) para el número de salidas impares entre los primeros i pasos. Todas las cotas de tiempo cuentan pasos de T.

- `Encuentro x h` exige Tⁱ(x)=Tʲ(Rᵈ(x)) para algún 1≤d≤7 y dos relojes 0≤i,j≤h.
- `Equilibrio x h` exige que, para un d permitido y algún i≤h, se cumplan a la vez Tⁱ(x)=Tⁱ(Rᵈ(x)) y sᵢ(x)=sᵢ(Rᵈ(x))+2d.

El ajuste 2d procede de la pendiente 9^d. La clasificación vale para cualquier entero positivo x, pertenezca o no a P. Llamamos vecinos a los enteros y=x+2^m v, v≥1. Fijan al menos los primeros m bits de x desde el menos significativo. Si x está en P y v es múltiplo de 27, y también está en P.

**Teorema.** Si h≤m y 3^h(R⁷(x)+1)≤2^m v, entonces

    Encuentro y h  ⇔  Equilibrio x h.

La vuelta desde el equilibrio vale para todo h≤m, incluso con v=0. El teorema permite que los relojes de y sean independientes. La sincronía se deduce. [recuperar, elevar y equivalencia](VecindadP.lean).

**Prueba.** Pongamos u=2^(m−h)v. La cota 2^h(Tⁱ(z)+1)≤3^h(z+1) para i≤h muestra que los iterados de x y de sus siete candidatos hasta h son menores que u. Al trasladar las paridades se obtiene

    Tⁱ(y)      = Tⁱ(x)      + 2^(h−i) 3^(sᵢ(x)) u,
    Tʲ(Rᵈ(y)) = Tʲ(Rᵈ(x)) + 2^(h−j) 3^(sⱼ(Rᵈ(x))+2d) u.

La igualdad obliga a igualar los términos constantes por reducción módulo u. Los coeficientes restantes son iguales. Separar las potencias de dos y tres da i=j y la igualdad de pesos ajustados. La implicación inversa se lee en las mismas fórmulas.

## El mejor plazo entre los vecinos

Fijemos un C impar positivo. Llamemos F(m) al menor plazo para el que existe algún entero t≥1 con encuentro en x+2^m C t. Tomar C=27 mantiene la fila de P. La elección de t es parte del mínimo. El resultado no limita por arriba el plazo de cada vecino particular.

1. **Si existe equilibrio**, F(m) permanece acotado desde cierta profundidad. Incluso se puede usar el mismo salto a la misma hora para todos los t. En sentido inverso, si hay un plazo fijo que funciona para un vecino en profundidades arbitrariamente grandes, existe equilibrio. [constante](VecindadP.lean).
2. **Si nunca hay equilibrio**, para k con R⁷(x)+1≤2^k se tiene

       ⌊(m−k)/2⌋ < F(m) ≤ 23m+100,    m≥k.

   Para la cota inferior basta aplicar el teorema con 3^h≤2^(2h). Para la superior se aplica la [elección de paridades](FaseSiete.lean) con altura auxiliar cero. Se elige un parámetro positivo añadiendo un período al residuo obtenido. [mitad, primer_salto y escala_lineal](VecindadP.lean). Ninguno de los dos casos presupone convergencia.
3. **Si además llegan a 1 el origen y sus siete candidatos**, en el segundo caso existe una constante k dependiente de x tal que

       m−k < F(m) ≤ m+k,    m≥k.

   [margen](MargenP.lean) permite usar la misma constante para todo C impar positivo. Para la cota inferior se elige un límite 2^k estrictamente mayor que todos los iterados de las ocho órbitas. Hasta m−k las fórmulas de traslado siguen teniendo restos acotados por ese límite. Una reunión daría equilibrio.

   Para la cota superior sólo hacen falta x y R(x). Si llegan a 1 en u y v pasos, a partir de ambos tiempos sus posiciones son 1 o 2. Los pesos aumentan una vez por cada dos pasos. La diferencia absoluta entre sₘ(x) y sₘ(R(x))+2 está acotada por G=u+v+3. Después de m pasos los vecinos dan dos sitios con pendientes 3^p C y 3^q C. Ordenarlos por pendiente deja una ventaja g≤G. Para sus posiciones a,b∈{1,2}, el error |b−3^g a|+3^g es a lo sumo 2^(2g+2). [Dirigir.dirigir](DirigirOnce.lean) elige t en una clase de reunión tras a lo sumo 16G+16 pasos adicionales. Esto da una constante suficiente, sin buscar la óptima.

## Dos obstrucciones dentro de P

La [prueba con 89](SieteRelojes.lean) ya distinguía la reunión a dos tiempos de una cita simultánea. Ahora se identifican dos orígenes de resto 20 módulo 27 con esa propiedad y se cuantifica su efecto en los vecinos. [PositivasP](PositivasP.lean).

| Origen | Primer tiempo en 1 | Primeros tiempos de los siete candidatos por orden de d | Paso de comparación |
|:---|---:|:---|---:|
|2828|83|56, 56, 40, 148, 148, 140, 110|148|
|Y(12)=137370551967459378662586958028|387|544, 544, 460, 460, 872, 582, 666|872|

Los primeros tiempos se calcularon por [iteración directa](evidencia_vecindad.txt). Lean comprueba en el paso de comparación que el origen está en 2, los siete candidatos están en 1 y sus magnitudes hasta ese momento son menores que 2^34 y 2^120, respectivamente. Las órbitas permanecen desfasadas para siempre. Una igualdad simultánea anterior habría persistido, así que también se excluye. Pese a ello, cada candidato se reúne con su origen usando dos tiempos distintos.

- En 2828+27·2^m t, t≥1 y m≥30, ningún salto admite ambos relojes ≤m−30. En efecto, 27·2^30>2^34. En la construcción de control con m=148,256,500 se alcanzó el primer salto en m+15 pasos. Es una medición del constructor.
- En Y(j)=27·2^54·9^j−16180 para j=12+2^m t, m≥6 y t≥1, ningún salto admite ambos relojes ≤m+57. Al escribir 9^(2^m t)=1+2^(m+3)q, el incremento de Y es 2^(m+57)·27·9^12 q. Para m≥6 ya vale q≥2^120. Se aplica la separación de los restos hasta el paso m+57 inclusive. En cada m también existen índices vecinos que consiguen los siete encuentros juntos, por [saltos_y](VerticeMersenne.lean).

El requisito de equilibrio en cada origen de P queda refutado por 2828. Su encuentro con los siete candidatos sí está demostrado. El ejemplo distingue los predicados locales y deja abierta la cuestión universal de encuentro.

## La misma distinción en los exponentes de Mersenne

Sean Z_c=3^c−1 y Z_b=3^b−1 con 1≤c≤b. Definimos `Estable c b h` por dos igualdades al paso h, la de posición y la de pesos totales sₕ(Z_c)+c=sₕ(Z_b)+b. Si se cumplen, se mantienen al avanzar los dos relojes.

Para N=2^m t con t≥1, h=m+3 y b+2h+1≤2·2^m, la existencia de una reunión con plazo h de Z_(c+2N) y Z_(b+2N) equivale exactamente a `Estable c b h`. [vecindad](VecindadMersenne.lean). La elección del umbral es suficiente. En efecto, 9^N=1+2^h q con q≥3^(b+h). Los términos constantes de las dos salidas al paso h son menores que q. La [sincronía](RELOJES_MERSENNE.md) reduce el examen a ese paso y la reducción módulo q separa de nuevo posición y pendiente.

Si el par de origen nunca es estable, todos estos vecinos exigen un plazo superior a m+3 y alguno se reúne en plazo ≤16(b−c)+23m+121. Si hay estabilidad en l, todos los vecinos con m+3≥l se reúnen en l. [constante, acotado y lineal](VecindadMersenne.lean).

Para c=32+2j y b=c+4 se observan tres comportamientos que Lean certifica.

| j | Posición y peso de Z_c en 500 | Posición y peso de Z_b en 500 | Consecuencia |
|---:|:---|:---|:---|
|0|(2,252)|(2,254)|Hay cita simultánea. La diferencia de pesos es −2 y se requería 4. Nunca hay estabilidad.|
|1|(2,256)|(2,252)|Ambas igualdades se cumplen. Hay estabilidad.|
|9|(2,244)|(1,260)|No hay cita simultánea. A 1 llegan en 333 y 490 pasos respectivamente.|

En j=9 y m≥6 se excluyen todos los encuentros hasta m+3 en los vecinos j+2^m t con t positivo. Alguno funciona hasta 23m+185. Los relojes de esta sección parten de Z. Las cotas desde Y son preguntas diferentes.

## Alcance y reproducción

Estas distinciones explican por qué una construcción local de subprogresiones no decide la llegada a 1 del entero alrededor del cual se construyen. La falta de equilibrio es compatible con la convergencia y con la existencia de vecinos que se reúnen usando plazos crecientes. Queda por encontrar una prueba que trate el encuentro del propio origen con dos relojes, incluso en ausencia de equilibrio.

[comprobar_ocho.sh](comprobar_ocho.sh) recompila los módulos y reproduce el [control entero](control_vecindad.py), con los parámetros y límites explícitos. Las comparaciones finitas no intervienen como hipótesis en las pruebas universales.
