# Ratón y Leonas · Primera fecha posible del reloj extremo

15 de diciembre de 2026 · [Construcciones](CINCO_EXTREMOS.md) · [Límites](COTA_TERMINO.md) · [Parejas](minimos_extremos_20261215.jsonl) · [Cruces](cruce_minimos_extremos_20261215.jsonl)

**En los 6800 padres, las fechas posibles para una primera F con un único visitante menor de reloj H+3 son todos los enteros desde el mínimo de cada fila.** La existencia a partir del mínimo está comprobada en Lean. La exclusión de las fechas anteriores y la enumeración al llegar al mínimo se apoyan en la prueba escrita y dos conteos enteros exhaustivos.

| n mod 9 | Mínimo H | c=9m−8n en el mínimo | Parejas examinadas al final | Clases en el mínimo |
|---:|---:|---:|---:|---:|
| 7 | 23 | 7 | 1 | 1 |
| 1 | 26 | −17 | 29 | 13 |
| 0 | 34 | 27 | 3 | 2 |
| 6 | 34 | 15 | 17 | 9 |
| 3 | 42 | −33 | 5 | 5 |

Una clase en la última columna es una progresión completa de paso 9·2ᴴ. Los cinco restos tienen 1360 padres cada uno. Se usa T en enteros positivos, con división por dos en pares y (3x+1)/2 en impares, continuando tras 1. La fecha se refiere a la [fórmula afín F](MESETA_UNIVERSAL.md#qué-visita-se-admite). Se pueden dar encuentros físicos con otros relojes.

## De todos los enteros a un árbol finito

Tomar el límite L de la fila. Hasta L se busca [Forzada](COTA_TERMINO.md#cómo-acortar-al-visitante). Para n≥378 equivale a la propiedad en toda su progresión. Por debajo quedan 27, 91, 111, 159 y 327. Los dos primeros no tienen F hasta 42. Los demás tienen ya una visita de reloj 1, 0 y 0 en 30, 21 y 21 respectivamente. En el corte 16 los 6800 padres carecen incluso de visitante admisible que sea menor sólo en una cola. Se excluyen así todas las fechas anteriores por prolongación.

Para cada padre r se parte de n=r+589824 y de cada m=(8n+c)/9 entero con −8L−17≤3c≤8L y c≡3 módulo cuatro. El desplazamiento inicial deja m positivo y menor. Para cubrir los primeros representantes también, se usan dos hechos. Toda solución con n≥378 da una progresión completa hacia arriba. Toda clase que sobrevive al final se comprueba desde el menor representante positivo de su resto. Por ello recorrer un período empezando en ese índice más alto no quita soluciones.

En el corte h=16 se mira el origen en h y el visitante en h+3. Si hay un sustituto del visitante con el mismo presupuesto y exponente que llega desde un menor, se descarta. También se descarta si sólo se hace menor al levantar el índice. La llegada se prolongaría hasta la reunión propuesta y el rival seguiría siendo distinto. Se mantienen en cada paso las desigualdades de [ambos prefijos](COTA_TERMINO.md). Duplicar el índice libre y elegir el resto 0 o 1 fija simultáneamente ambas paridades.

Sean x,y los dos sitios y w,v sus pesos, descontando dos impares a v. La primera coincidencia x=y, w=v es la única que interesa. Se impone que no haya F previa y que en el otro sitio del paso anterior sólo esté el menor elegido. En efecto, las dos últimas entradas son distintas. Si tuvieran igual paridad, se habría dado ya la coincidencia un paso antes por inyectividad en cada paridad. Todo visitante de reloj positivo ha de pasar por uno de los dos sitios. El reloj cero está excluido por 3ʷ≥2ʰ y la imposibilidad de igualdad con h>0. Ambas condiciones se comprueban también por inversión del sitio final.

## Dos formas de limitar las ramas

En el [primer cálculo](control_minimos_extremos.py), desde un sitio de peso ajustado w se acota el aumento de la coordenada normalizada durante L−h pasos, medido en unidades del sitio actual. Es cero en L. Si B es la cota, tomar el máximo entre

    2B(w,h+1) si 3ʷ≥2^(h+1),    (1+2B(w+1,h+1))/3 siempre.

La primera opción lee un par y la segunda un impar. Se guarda 3^(L−h)B como entero. Si 3ʷy−3ᵛx es positivo debe ser a lo sumo 3ᵛB(w,h). En el sentido opuesto se intercambian los sitios. Una reunión anterior se puede prolongar en el cálculo escogiendo impares compartidos hasta L.

En el [segundo cálculo](verificar_minimos_extremos.py) se conserva D=(3ʷy−3ᵛx)/3^min(w,v). La paridad u de x fija la de y por t=(u+D) módulo dos. Para w′=w+u, v′=v+t se usa

    2·3^min(w′,v′)D′=3^(min(w,v)+u+t)D + 3^w′·t − 3^v′·u.

En los dos caminos normalizados, el incremento de un impar por paso es a lo sumo 1/3. Por tanto se necesita 3·2ʰ|D|≤(L−h)·3^max(w,v). Sólo al final se reconstruye el índice bit a bit y se comprueba cada encuentro desde los dos enteros. Las inversas saltan grupos de pares.

## Por qué se necesitan los dos controles del último paso

De las 55 parejas que llegan a la prueba final, siete ya tenían F y otras 18 tienen un competidor por el lado del visitante. Las 30 restantes ocupan 25 padres. Por ejemplo, 131280895 y 116694127 se reúnen en 336838490 al paso 24 y 27. Hay también visitantes de relojes 6 y 8. Ese encuentro no demuestra que hagan falta los tres pasos adicionales. En las filas aceptadas se puede [alargar la espera](TREINTA_CALENDARIOS.md) desde el prefijo que termina dos pasos antes.

Las [filas](minimos_extremos_20261215.jsonl) contienen resto módulo nueve, c, H, n, m, sitio, peso del origen y dos bits. El primero exige ausencia de F previa, el segundo unicidad en el sitio del menor un paso antes. El [cruce](cruce_minimos_extremos_20261215.jsonl) separa resto y fecha. Son cuentas de parejas y no se suman como masas de padres.

    python3 -B control_minimos_extremos.py --ruta .
    python3 -B verificar_minimos_extremos.py --ruta . --pendientes pendientes.txt

Generar la lista de [QuinceMenos](QuinceMenos.lean) como en [la rama impar](RAMA_IMPAR.md#reproducción). Coinciden [el recorrido por prefijos](evidencia_minimos_extremos.txt) y [el de diferencias](evidencia_verificar_minimos_extremos.txt). La tabla indica un mínimo al variar el origen en el resto elegido. No da un plazo máximo para los demás números del mismo resto.
