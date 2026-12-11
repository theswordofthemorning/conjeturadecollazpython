# Vicuñas. Tamaño del menor entero positivo en las clases anidadas de las dos referencias

Sean r/q una de las [dos referencias](OPTIMO_DE_LA_PROGRESION.md), B,M enteros positivos, P=2ᴮ3ᴹ y x₀ el menor entero positivo con x₀≡−1 mod 2ᴮ y qx₀≡r mod 3ᴹ. Cuando B y M tienden a infinito, **log x₀ / log P tiende a uno**. Esto precisa la escala logarítmica del primer ejemplo de esas familias. La razón x₀/P puede ser pequeña y la prueba no da un umbral numérico a partir del que valga una tolerancia prefijada.

## Demostración

En la versión p-ádica del teorema de los subespacios de Schlickewei tomamos dimensión dos, dos formas por lugar y el vector entero primitivo (x,1), x≥1. En el lugar real elegimos (X,Y), en el lugar 2 elegimos (X+Y,Y) y en el lugar 3 elegimos (qX−rY,Y). Cada pareja es independiente en su lugar, pues q≠0. El producto de valores absolutos de las seis formas en (x,1) vale

    x · |x+1|₂ · |qx−r|₃.

Si P≥x^(1+ε) y x satisface las dos congruencias, el producto es ≤x^(−ε). El teorema sitúa estos vectores en finitas rectas racionales por el origen. Cada una contiene a lo sumo un punto (x,1). Por tanto para todo ε>0 y todo x suficientemente grande compatible se cumple P<x^(1+ε), uniformemente en B,M. El caso de forma nula no se presenta aquí. Usamos el teorema 1.1 con r=n=2 y C=1 en la notación de la fuente. [J.-H. Evertse, The p-adic Subspace Theorem, pp. 1–2](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

El teorema chino da x₀≤P. A la vez x₀≥2ᴮ−1 tiende a infinito. Las dos desigualdades y la arbitrariedad de ε prueban el límite. El alcance se restringe a las ramas con las formas fijadas. Las clases residuales de otras ramas pueden obedecer condiciones diferentes.

## Consecuencias para las ventanas sin visita

En la [precisión suficiente](PRECISION_DEL_COSTE_OPTIMO.md) para H=D=L se usa B=L+3 y M=max(2,⌈(L−1)log₃2⌉). Por tanto log₂P=2L+O(1). El **menor** positivo de la clase tiene 2L+o(L) bits y desde ese primer representante rigen los dos inventarios por la [comparación física](UMBRAL_DE_LA_RAMPA.md). Si el mismo mínimo permanece en todos los niveles desde L hasta L+k, la cota inferior en L+k y la superior en L obligan a k=o(L) cuando L crece. Esto permite mesetas de longitud creciente.

Para la precisión conjunta mínima M*(L) entre M≥2 también vale log₂ x₀=(1+o(1))(L+3+M*(L)log₂3). En efecto, el [presupuesto inverso](PRESUPUESTO_INVERSO_UNIFORME.md) obliga a M*(L) a crecer al menos linealmente, pues toda clase unidad de M cifras permite un menor en h≤⌊19M/6⌋+14. Por otra parte, la [holgura del reloj](HOLGURA_DEL_RELOJ.md) da M*(L)≤⌊L log₃2⌋−A para todo A fijo y L suficientemente grande. De ahí P=o(4ᴸ) para la precisión mínima. Como ya vale el inventario en el primer positivo, se obtienen ejemplos de ambas garantías de tamaño o(4ᴸ). Esto no determina el coeficiente asintótico de M*(L).

El [programa](cotejar_altura_de_las_clases.py) levanta los mínimos consecutivos y los contrasta en los niveles indicados resolviendo el teorema chino en orden inverso. Entre L=8 y 4096 la mayor meseta observada dura nueve niveles en la primera referencia y ocho en la segunda. En L=4096 los dos mínimos tienen 8194 bits. Estas cifras corresponden a la precisión suficiente. [Salida exacta](evidencia_altura_de_las_clases.txt). El límite tiene prueba escrita mediante el teorema externo.
