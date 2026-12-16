# Ratón y Leonas · Visitar el origen o su vecino derecho

15 de diciembre de 2026 · [Las cifras ternarias](PASO_TERNARIO.md) · [Lean](DosDestinos.lean) · [Conteo](evidencia_destinos.txt) · [Contraste](evidencia_contraste_destinos.txt)

**Una visita de un menor a n o a 3n+2 reduce n.** El segundo destino permite aprovechar la copa aunque el encuentro con n requiera una espera variable. Juntando esta regla, hasta 16 cifras ternarias efectivas, con las [reducciones de paso 9·2³⁰](ENLACES_POSTERIORES.md) se alcanza el **71,89471 %** de los 6800 padres. Para esa combinación, incluso admitiendo un reloj sin tope hacia los dos destinos, la densidad es a lo sumo **72,270648 %**. El límite se refiere a esa selección de sitios. Buscar otras posiciones del camino cambia la pregunta.

## Dos fórmulas para familias completas

El atajo T divide los pares por dos y da (3n+1)/2 en los impares positivos. Seguimos después de 1. Dos positivos son idénticos si se reúnen a tiempos independientes. Fijar n>1 y un m positivo menor.

Si m visita n, se tiene la reunión. Si m visita 3n+2 y n es par, n baja en un paso. Para n impar tomar

    x=(n−1)/2,    y=T(n)=3x+2,    z=T(3n+2)=3y+2.

Por [Conservación](Conservacion.lean) el centro se reúne con el izquierdo o con el derecho. En el primer caso n se reúne con x, y en el segundo con m. Los dos son positivos menores que n. Se conserva el parámetro del origen sin necesidad de decidir antes cuál de los dos sirve.

| Para todo t≥0 | Menor m | Visita |
|---|---|---|
| n=81t+10 | 64t+7 | T⁶(m)=n |
| n=81t+60 | 64t+47 | T⁶(m)=3n+2 |

El peso del visitante es cuatro en la primera y cinco en la segunda. [DosDestinos](DosDestinos.lean) certifica las dos filas completas, la ley para cualquier visitante y la equivalencia con Collatz al suprimir estos restos de la lista pendiente. Se pueden retirar 2720 de las 61 200 clases al subdividir los 6800 padres en nueve. Quedan 58 480 en ese refinamiento previo a otros cruces. No se resuelve un padre original entero. La cantidad retirada coincide con el conteo de F₄ a 16, pero son selecciones distintas. En el [censo](evidencia_cuarto.txt) hay dos ganancias en 0 módulo 9 y dos ausencias en 6. Las fórmulas aquí resuelven una extensión de cada padre en 1 y 6.

## Todas las ramas hasta una precisión

Sea e=0 para el propio n y e=1 para 3n+2. Retroceder desde 3ᵉ(n+1)−1 durante j pasos, w de ellos por la inversión impar. Llamar u=w−e al exponente efectivo. La expresión antes de normalizar es

    (2ʲ3ᵉn+c)/3ʷ,     c inicial = 3ᵉ−1.

La inversa par duplica c. La impar cambia c por 2c−3ʷ y aumenta w en uno. Para e=1 la primera inversión impar debe dar un numerador divisible por tres. Tras ella la condición de integridad es un único resto módulo 3ᵘ. La divisibilidad final implica todas las anteriores al retroceder la ecuación del numerador, puesto que 2 es unidad módulo 3. Las inversas legales conservan la positividad.

Se detiene cada rama la primera vez que 2ʲ<3ᵘ. El paso que cruza es impar y j=⌊log₂(3ᵘ)⌋. Si el aumento de ese piso al pasar de u−1 a u vale uno con u>1, no hay primer cruce. Para u≤16 se comprueba en las 169 556 palabras que la constante normalizada es negativa y el menor representante positivo tiene visitante positivo menor. La pendiente preserva el orden en toda la clase. Basta una vez por resto, eliminando las extensiones de clases que ya tenían visita a cualquiera de los dos destinos.

Quedan **44 489 clases disjuntas de longitudes distintas** entre los cinco restos pendientes. La tabla cuenta las extensiones al módulo 3¹⁶ dentro de cada resto.

| n módulo 9 | Cubiertas | Total | Pendientes al paso 30 con el criterio original |
|---:|---:|---:|---:|
| 0 | 227 371 | 4 782 969 | 6 915 175 |
| 1 | 979 977 | 4 782 969 | 6 914 744 |
| 3 | 65 310 | 4 782 969 | 6 915 175 |
| 6 | 926 786 | 4 782 969 | 6 915 175 |
| 7 | 57 285 | 4 782 969 | 6 914 837 |

En cada clase de paso 9·2³⁰ el índice recorre exactamente una vez esas 3¹⁴ extensiones por período. La cifra binaria no se elige de nuevo al cambiar el destino. Multiplicar cada fila por su propia cantidad pendiente da **32109535453/340270905699** del resto y **394145977277/548226662400** del total, incluidos los enlaces de paso nueve ya acreditados. La ganancia son unos 2,92849 puntos. Esta cuenta y el [70,34840 % de paso 81](PASO_TERNARIO.md) comparten gran parte de las reuniones. No se han sumado.

## Cuánto puede aportar un reloj ilimitado

La densidad natural de n con visitante a alguno de estos sitios existe. Para palabras de longitud fija, la comparación entre visitante y n se decide por la pendiente salvo una cantidad finita de n. Una pendiente igual a uno exigiría la palabra vacía con e=0, que no da un menor. Para n≤X ambos destinos y el visitante están en I=[1,3X+2]. Por [el argumento de imagen pequeña](../revision20261209/VISITAS_SIN_TOPE.md), a tiempos ≥L desde I se alcanzan a lo sumo (L+1)|Tᴸ(I)| destinos en I. Cada destino corresponde a lo sumo a dos n. Dividiendo por X y pasando primero X y luego L al infinito se obtiene error cero. Vale también en cada progresión fija. Así se puede acotar la densidad con el árbol de primeros cruces, incluso si hay visitas tardías cuyo aditivo invierte la comparación para algún número pequeño.

Una hoja con exponente u tiene masa a lo sumo 3⁻ᵘ en todos los positivos. Para los prefijos abiertos usar el potencial

    P(j,u)=3ᵘ/4ʲ.

Los dos hijos tienen potenciales P/4 y 3P/4. Al cruzar, 3⁻ᵘ≤P. Por inducción sobre cualquier profundidad finita, P acota la suma de las masas de todos los primeros cruces futuros. El paso al límite usa sumas crecientes no negativas.

En el nivel 18 se descartan ramas que ya cruzaron, inversiones imposibles y prefijos que fijan un resto fuera de los cinco o ya cubierto por la lista finita. Toda primera hoja anterior tiene u≤16. A partir de ahí agrupamos por u y permitimos ambos hijos, aun si una congruencia posterior podría descartarlos. Se retiran los nuevos cruces y se suma 3⁻ᵘ sólo si u>16. Hasta j=240 esa parte es a lo sumo 0,006729301 sobre todos los positivos. El potencial restante es a lo sumo 0,000000428. Las cotas publicadas abajo usan los racionales antes de redondear.

* Dentro de los cinco restos, ponderados por igual, la parte enlazada a través de los dos destinos está entre 752243/7971615 y 0,106479. Se multiplica la cola por 9/5.
* En la unión con el paso 30, la cola se multiplica como máximo por 9·6915175/111411200. La fracción total es a lo sumo 0,72270648. El incremento pendiente por este método es inferior a 0,376 puntos porcentuales.
* Incluso si se concentraran todas las visitas en un solo resto, la fracción condicional sería a lo sumo 5·0,106479. Como la ley ternaria se mantiene en cada progresión binaria compatible, **ninguna de las 34 575 106 subclases pendientes puede quedar completamente reducida por estos dos destinos**, ni con todos los relojes.

La conclusión orienta la siguiente tanda hacia sitios posteriores, dependientes del mismo n. Una reducción a un menor deja abierta la llegada a 1 del visitante. La cota superior no limita las demás vías de reducción.

## Reproducción y alcance formal

    python3 -B dos_destinos.py --ruta . --k 16 --inicio 18 --fin 240
    python3 -B contraste_destinos.py --ruta . --k 16 --inicio 18 --fin 240

[Inversión por bloques](dos_destinos.py) y [construcción hacia delante](contraste_destinos.py) coinciden en las huellas de las palabras y clases. La segunda reitera el visitante de cada palabra y verifica la cola descontando del potencial inicial en vez de sumar el final. [Tabla](ganancias_destinos_20261215.jsonl) con u, los recuentos de cada par de destinos en orden de resto 0, 1, 3, 6, 7, las dos ganancias ponderadas y su acumulado. La primera palabra en el orden (u,r,j,constante,e) recibe el crédito en caso de empate. El acumulado divide por 111411200·3¹⁴ para expresar la ganancia entre los padres. [Estratos del cruce](por_resto_cuarto_20261215.jsonl).

Lean 4.32.2 verifica derecha, destinos, dos y pendiente tras compilar QuinceMenos y Conservacion. Los listados de axiomas sólo emplean propext, Classical.choice y Quot.sound. El censo general, las densidades y el control de la cola son cálculo entero y prueba escrita.
