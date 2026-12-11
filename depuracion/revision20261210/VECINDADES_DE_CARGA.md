# Alpacas y Cigarras. Alrededor de un cambio de carga suelen quedar sólo dos etiquetas

Use el atajo T y asigne a cada semilla terminante la carga λ=E−2O hasta la primera llegada a 1, con E el número de pasos de T y O el de salidas impares. Asigne ⋆ a las semillas no terminantes. Para Y grande, c>1 fijo y b=log₂ Y considere los enteros n de [Y,cY). Los vecinos pueden sobresalir de esa ventana. Sea R≥1 entero, a lo sumo una potencia fija de b.

* La fracción de **todas las semillas** en que λ(n)≠λ(n+1) y aparece una tercera etiqueta en [n−R,n+R+1] es O(R(1+ln b)²/b).
* La fracción en que [n−R,n+R] contiene tres o más etiquetas es O(R²(1+ln b)²/b). Para R fijo ambas cotas mejoran a O_R((1+ln b)^(3/2)/b).

Estas cotas son incondicionales, también si la cuenca de 1 tiene densidad inferior a uno. En las comparaciones de etiquetas, λ(n) incluye la posibilidad ⋆ según la convención anterior.

Por la [cota de cambios por ventana](../revision20261209/LONGITUDES_PIEZAS.md), bajo los insumos de la ley débil de carga allí explicitados, hay al menos c₁Y/√b cambios en [Y,cY). Por tanto, si se elige **un cambio** dando el mismo peso a cada n con λ(n)≠λ(n+1), con probabilidad tendente a uno **todos** sus vecinos hasta R=o(√b/(1+ln b)²) por cada lado tienen una de esas dos etiquetas. Esto vale en la ventana de 6,5 %.

Si se elige en cambio **una semilla de carga exacta q**, la [cota puntual de ocupación](../revision20261209/VENTANAS_CARGA.md) da ≥c₂Y/√b tales semillas en [Y,1,065Y), uniformemente en |q|≤K√b, bajo los resultados de Leen y el insumo de predecesores positivos indicados allí. En esta muestra, con probabilidad tendente a uno, aparecen la carga q y **a lo sumo otra etiqueta** en todo radio R=o(b^(1/4)/(1+ln b)). Incluye q=−12. Se trata del entorno de una semilla de carga q; la media por pieza al ponderar por igual los comienzos de piezas de carga q sigue abierta.

## Transferencia de las tres trayectorias

Tome h=⌊b/2⌋ pasos. Para |j|≤R+1 y Y grande, ningún prefijo de longitud h de n+j toca uno, pues Tⁱ(n+j)≥(n−R−1)/2ʰ>1. Si en h dos sitios y sus pesos coinciden, las dos semillas tienen la misma etiqueta final: comparten todo el camino restante o ambas son no terminantes. Tres etiquetas diferentes exigen por tanto tres clases distintas de fusión. En [Y,cY), el resultado de los h pasos para una triple comparación equilibrada depende sólo de n módulo 2ʰ, pues se cancelan las pendientes al igualarse los pesos. Al tomar densidad finita el error respecto a las clases uniformes es O_c(2ʰ/Y)=O_c(Y^(−1/2)).

Para R fijo basta el [teorema de tres trayectorias](TRES_TRAYECTORIAS.md) en los correspondientes tríos de traslaciones. Si se fija el cambio entre n y n+1, una tercera etiqueta aporta un trío (n,n+1,n+j). Se suman O(R) posibilidades. Si se fija sólo el centro n, tres etiquetas en la ventana implican algún trío (n,n+i,n+j) con tres etiquetas distintas; se suman O(R²) posibilidades. Este conteo explica los dos radios diferentes.

## Uniformidad en el radio

Para A fijo, un trío de semillas x+dᵢ con |dᵢ|≤hᴬ y pesos iniciales cero satisface, uniformemente en las tres traslaciones,

    P(tres clases de fusión a fecha h) ≤ C_A (1+ln h)²/h.

Indicamos las dependencias que cambian en la prueba por el producto de desfases. Para una pareja, los aditivos iniciales relativos tienen módulo ≤2hᴬ. En q₀=⌈C_A ln(2+h)⌉ pasos la [recurrencia del momento normalizado y la barrera](CIGARRAS_ORDEN_DE_LA_COLA.md#cota-con-constantes-y-sesgo-del-recuento-de-salidas) dejan esperanza de recompensa futura ≤31, por elección de C_A. Hasta q₀ el número medio de salidas es el incremento esperado del nivel, ≤√q₀ por las dos cuentas binomiales. Así, el número total esperado de entradas en tramos de orden estricto es O_A(√ln(2+h)).

A partir de q≥2q₀, la recompensa pendiente en q es O_A(√ln(2+h)/√q). En efecto, para la pareja su cola en q/2 es O_A(√ln(2+h)/√q) por Cigarras. En la recurrencia u_q≤(97/100)^(q−⌊q/2⌋)u_(⌊q/2⌋)+(50/3)p_(⌊q/2⌋), el momento en q/2 ya está acotado y el término geométrico también cumple esa cota. La barrera para la recompensa pendiente termina la estimación.

Para √h≤t≤h use el umbral de desfase m=⌈ε√t⌉ con ε fijo y pequeño. Las entradas hasta 2q₀ cuestan O_A((1+ln h)^(3/2)/m²) al estimar la probabilidad de alcanzar G,J≥m: el otro desfase nunca supera 2q₀+1 en esas fechas y el producto al entrar es a lo sumo ese valor. Después se usan ventanas diádicas hasta m² como en la prueba del trío. Fuera de un error O(h^(−4)) por ventana, el mayor desfase es ≤C√(q ln(2+h)); se multiplica por el número medio de entradas O_A(√ln(2+h)/√q). La suma de O(ln h) ventanas cuesta O_A((1+ln h)²/m²), y las entradas posteriores a m² cuestan O_A(√ln(2+h)/m²). Los tres pesos iniciales son iguales.

En el argumento a fecha ⌊t/2⌋, los interceptos formales tienen momentos de raíz uniformes porque ya transcurrieron ≥q₀ pasos para h grande (amplíese C_A para cubrir la contracción marginal). Se pueden truncar en t⁶ con error O(t^(−3)). Con un desfase ≤m, la probabilidad condicional de mantener tres clases en los pasos restantes es ≤1/4 para todo t≥√h y h grande. Por tanto F(t)≤F(⌊t/2⌋)/4+C_A(1+ln h)²/t. Se itera sólo hasta el primer plazo por debajo de √h; el resto 4^(−J) es O(1/h). Así se obtiene la cota uniforme y se pueden sumar los tríos de la ventana. El término discreto O_c(Y^(−1/2)) por trío también queda absorbido en las cotas declaradas.

[Medición en la ventana original y cotejo de la implicación por enteros](cotejar_vecindades_carga.py) · [Evidencia](evidencia_vecindades_carga.txt). Los conteos finitos distinguen el muestreo en todos los cambios del muestreo en la carga −12. La prueba asintótica usa las dos leyes externas únicamente para los denominadores condicionados que las necesitan.
