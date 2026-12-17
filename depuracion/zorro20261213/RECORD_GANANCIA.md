# Ratón, Leonas, Cigarras y Vicuñas · Los récords aportan terminales distintos

17 de diciembre de 2026 · C207, B198 y A197 · [Primer exceso](RECORD_FUENTE.md) · [Evidencia](evidencia_record_ganancia.txt)

Usar T(x)=x/2 para pares y (3x+1)/2 para impares positivos, también tras 1. En la red P,D,R,V e inversas bajo M, sea m>1 el mínimo de una componente. En el [emparejamiento](EMPAREJAR_FUENTE.md) sólo están activas las flechas de precio ≤M. La cadena de m, incluido m, queda fuera de los circuitos activos.

## Una flecha por récord

Para el índice n≥0 poner cₙ=24n+17. El evento en i es la visita de T^(i+2)(m) a 27n+20. Registrar el precio cₙ si es estrictamente mayor que m y que todos los precios anteriores, partiendo en i=0. Esto equivale a ser el primer evento exterior bajo cₙ−1.

Suponer que hay algún evento exterior bajo M. Esto ocurre en particular si m tiene una caída ordinaria estricta en alguna fecha, por [AntesDelEvento.obliga](AntesDelEvento.lean). Entonces **cada precio récord cₙ≤S≤M aporta un terminal x distinto con m<x<cₙ, en la misma componente y fuera de los circuitos activos**. Es el destino de la flecha que parte de sₙ.

En efecto, el [primer exceso](RECORD_FUENTE.md) bajo cₙ−1 proporciona una ruta de m a sₙ que permanece activa bajo M. Bajo M la ruta de m acaba en la fuente de precio >M correspondiente al primer evento exterior. Las rutas son comparables por ser única la salida de cada nodo, y sₙ no puede ser ese último nodo. Por tanto sₙ tiene flecha activa y su destino x pierde la minimalidad a precio cₙ, de modo que x<cₙ. Está en la cadena desde m, carece de circuito y es mayor que m. El precio de cada destino es único. Dos componentes distintas tampoco comparten un destino.

Así los récords estrictos de la sucesión de precios de las flechas, con suelo m, son precisamente los de la órbita de precio ≤M. Para el sentido restante, la ruta anterior a una flecha récord de precio cₙ ya existe a techo cₙ−1. Se aplica de nuevo el primer exceso. [RegistroCadena](RegistroCadena.lean) formaliza la aportación de cada récord y su unicidad por destino.

## Un criterio que lee dos bits

Fijar m<2ʰ y gᵢ=3^rᵢ/2ⁱ, con rᵢ el número de impares en las primeras i entradas. En una fecha i≤h con

    gᵢ > máx_{j<i} gⱼ,       3 ≤ gᵢ < S/(2·2ʰ)

se obtiene un récord útil si las entradas en i e i+1 son par e impar. Equivale a y=Tⁱ(m)≡2 módulo 4.

El tramo hasta el récord acaba en dos entradas impares en i−2 e i−1. Hay al menos dos pasos y todo sufijo no vacío de los i pasos tiene ganancia superior a uno. En longitud dos se necesitan ambos impares. Así y≡8 módulo 9 y por tanto y=36n+26. El precio cₙ=(2y−1)/3 supera m porque y≥3m. La [cota afín](RetornoExcursion.lean) da y<gᵢ(m+2ⁱ)<S.

Todo valor anterior es estrictamente menor que y, también por la ganancia de cada sufijo. Un evento previo de precio ≥cₙ exigiría una entrada de al menos 36n+26 por las [dos formas](PrimeraMarca.lean). Esto prueba el récord. Además cada éxito tiene un y distinto. [RecordGanancia](RecordGanancia.lean) y [CantidadRegistros](CantidadRegistros.lean) dan la comparación y el conteo de terminales adicionales cuando hay caída.

El [control](control_record_ganancia.py) coteja los récords por precios y por visitas ordinarias. Bajo M=8388608 se contaron 211 mínimos mayores que 1 menores que 2¹⁸, con 488 récords activos, de los que 194 se reconocen por el criterio con h=18 y S=M. Se verifica la existencia del evento exterior por recorrido directo. La caída hasta h es una condición más restrictiva y se informa por separado.
