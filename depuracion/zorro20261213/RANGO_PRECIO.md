# Ratón, Leonas, Cigarras y Vicuñas · Mediana y conteo de mínimos con tres familias

17 de diciembre de 2026 · C230, B221 y A220 · [Tercer precio](TERCER_PRECIO.md) · [Evidencia](evidencia_rango_precio.txt)

En los positivos con T(x)=x/2 en pares y (3x+1)/2 en impares, tomar los U(X) terminales 1<m≤X de la red P,D,R,V. Ordenar H(m)/m de menor a mayor, dejando al final los precios infinitos. H(m) es el primer techo que permite conectar m con un positivo menor. Usar el puesto ⌈U(X)/2⌉ para la mediana inferior.

## La mediana se acerca por encima

Se tiene, para X entero que crece,

    mediana(X) = 27/16 + 345/(112X) + O(log X / X²).

En efecto, sea Aᵢ(X) el número de terminales hasta X de la familia i de la [tabla exacta](TERCER_PRECIO.md), numerada desde 1. Las tres familias preceden a todos los demás precios. Sus intervalos están ordenados y disjuntos por las igualdades 3H=4m−1, 2H=3m+1 y 16H=27m+23 con m≥11 en la segunda. Dentro de la primera familia se ordena por m creciente y en la segunda y tercera por m decreciente. [RangoPrecio](RangoPrecio.lean) caracteriza el intervalo abierto (27/16,23/13) y verifica el orden de la tercera.

La cuenta por congruencias de abajo da las siguientes equivalencias con error aditivo O(log(2X)) en cada entrada.

    (U,A₁,A₂,A₃)(X) = (X/12)(1,1/6,5/16,5/128) + O(log(2X)).

Como 23/48<1/2<199/384, para X suficientemente grande ambos puestos centrales caen en la tercera familia. Su fracción recorrida dentro de ella es (1/2−23/48)/(5/128)=8/15 salvo error O(log X/X). Más precisamente, si m es el terminal elegido, el puesto es A₁(X)+A₂(X)+A₃(X)−A₃(m−1). Así m=7X/15+O(log X) y sustituir en 27/16+23/(16m) da la fórmula, que vale también para la mediana superior y su promedio con la inferior.

## Conteo exacto hasta 9M≤16X+8

Para 1≤X≤M en esa región, escribir L=⌊(M−17)/24⌋ y

    (b₁,b₂,b₃) = (⌊(X−13)/18⌋, ⌊(X−11)/16⌋, ⌊(9X−83)/128⌋).

Denotar por Sᵢ(j) el número de índices de la familia i en [0,j], cero si j<0. Entonces Aᵢ(X)=Sᵢ(bᵢ). Sea E(M) el número de [cierres](CIERRE_TECHO.md) de precio ≤M y N(X,M) el número de mínimos distintos de 1 hasta X bajo el techo M. Vale exactamente

    N(X,M)−E(M) = U(X)−(L+1)+Σᵢ [Sᵢ(L)−Sᵢ(mín(L,bᵢ))].

En efecto se pierden L+1−E(M) terminales distintos hasta M. Sólo se reintegran las pérdidas con m>X. Para una pérdida fuera de la tabla, 16m≤9M+7≤16X+15 lo impide. [RangoPrecio.exterior](RangoPrecio.lean) formaliza la reducción, con [RazonPrecio.cuenta](RazonPrecio.lean) para la identidad individual. El término E queda explícito. Para K=M/X, uniformemente en la región,

    N(X,M)−E(M) = (X/24)[2−K+(K−4/3)₊/4
                      +(5/12)(K−3/2)₊+(5/108)(K−27/16)₊] + O(log(2X)).

Para M=⌊KX⌋ con 1≤K≤16/9 fijo, dividir por X y usar [E(M)=o(M)](SUMA_PERIODOS.md) da el mismo límite para N/X.

## Cálculo

Para U clasificar m+1=2ʳv con r≥2. Se requiere v≡3·(−1)ʳ módulo 4 y 3∤v. Son dos clases módulo 12 por r. Sumando (X+1)/(6·2ʳ)+O(1) hasta r=⌊log₂(X+1)⌋ se obtiene X/12+O(log(2X)).

Para Sᵢ, la primera familia requiere 9n+7≡3·(−1)ʳ2^(r−1) módulo 2^(r+1) para algún r≥2. Las otras dos excluyen esas clases en cinco residuos módulo 9 y cinco módulo 81 respectivamente. El teorema chino permite contar cada intersección con una división entera y un resto. La suma se corta cuando 2^(r−1)>9j+7. Resultan las densidades 1/4,5/12,5/108 con error O(log(2+j)). Por tanto [el programa](rango_precio.py) obtiene los conteos con O(log(2X)) operaciones aritméticas y el terminal de un puesto cubierto con O(log²(2X)) por búsqueda binaria. Los enteros tienen O(log(2X)) bits.

    python3 -B rango_precio.py --hasta 1000000 --techo 1700000

El [control](control_rango_precio.py) compara 58048 pares X,M con la red completa, y los 706 puestos cubiertos hasta X=16384. Aplica la selección por congruencias hasta X=10⁴⁰. No se observan cierres en el cotejo directo. La aritmética de frecuencias, las sumas y el desarrollo asintótico son pruebas escritas.
