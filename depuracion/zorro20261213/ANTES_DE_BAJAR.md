# Ratón y Leonas · Reunirse con un menor antes de bajar

15 de diciembre de 2026 · [Copa de los radios](COPA_RADIOS.md) · [A los 6800 padres](NIVELES_EN_PIE.md) · [Cualquier prefijo](PREFIJO_EN_PIE.md) · [Evidencia](evidencia_descenso_radios.txt)

**En 972 de los 1918 padres hay progresiones con enlace a un menor y sin descenso del origen en los 52 primeros pasos.** En cada una se puede fijar después cualquier espera finita adicional. Esta comparación distingue la ganancia frente al ensayo anterior de la ventaja temporal frente al descenso ordinario. Las primeras muestras de un testigo por padre bajaban todas antes o al llegar al corte 52. Hubo que volver a todas las clases contadas para encontrar las que permanecían arriba.

## Un ejemplo con diferencia nueve

El origen n=399310875 pertenece al padre 27. El visitante m=379033371 es menor. El primer sitio llega en 31 pasos al mismo 648345305 al que llega el segundo en 23. El descenso de n por debajo de sí mismo ocurre por primera vez en el paso 37. En la familia completa

    n = 399310875 + 9·2³¹ t,
    m = 379033371 + 2²³·3⁷ t,    t≥0,

la reunión se mantiene y el origen sigue por encima de su comienzo hasta el paso 31. Los pesos son 20 y 15. La salida común aumenta en 3²² por unidad de t.

Para cualquier K≥0 se puede escoger un resto de t módulo 2ᴷ que haga la salida común congruente con −1 módulo 2ᴷ. Así se leen K entradas impares adicionales. El menor ya está enlazado en 31 y el descenso ordinario sigue sin ocurrir hasta 31+K. La familia depende de K. No se afirma que un mismo entero evite bajar para siempre.

## Cuánto aporta la reunión

Usamos T en positivos con (3x+1)/2 para el impar y x/2 para el par, incluso después de 1. El peso wᵢ cuenta las entradas impares desde 0 hasta i−1. Si 3 elevado a wᵢ supera 2ⁱ, entonces Tⁱ(n)>n. Si es menor, todos los miembros suficientemente grandes de la clase bajan en ese paso por la fórmula afín. La igualdad entre las potencias es imposible para i positivo. De aquí se obtiene un criterio de clase completa y, al contar en densidad natural, la misma clasificación para el descenso. Se permiten excepciones finitas en las clases con pendiente inferior a uno.

Se conserva exactamente la [selección de ganancias con radio mínimo](COPA_RADIOS.md#regla-antes-de-contar). La unidad es un resto de t módulo 2³⁶ dentro de un padre módulo 589824. En cada resto se compara la primera reunión con el visitante elegido que tenga igual peso desde la visita con el primer prefijo de pendiente inferior a uno.

| Relación entre los dos instantes | Clases de parámetro |
|---|---:|
| La reunión se adelanta | 965181857 |
| Empatan | 3320332496 |
| El descenso se adelanta | 3607357628797 |
| Total de ganancias de la tanda | 3611643143150 |

Dentro de la primera fila, **328124585 clases** preservan el origen hasta el paso 52 inclusive. La primera fila constituye el 0,02672 % de la ganancia por radio mínimo. Tiene interés para la forma de la reducción. En la gran mayoría de las clases de este ensayo ya había un descenso ordinario anterior.

## Conservar el lado del origen

Al hacer [el recuento por estados](COPA_RADIOS.md#cómo-se-cuentan-las-continuaciones) se podía intercambiar el orden de los dos sitios. Para comparar con el descenso hace falta saber cuál es el origen. Si las salidas parciales son x,y y g es el peso del visitante menos el del centro desde los cortes de partida, guardar

    D = 3^max(0,−g) y − 3^max(0,g) x.

La paridad u del centro fija v=(u+D) módulo 2. El nuevo desnivel es h=g+v−u. Con a=max(0,−h), la siguiente diferencia es

    D′ = [3^(a+v−max(0,−g)) D + 3ᵃv − 3^max(0,h) u] / 2.

Se suma u al peso del origen. Al llegar por primera vez a (0,0) se compara la pendiente de ese corte con uno. Para la condición hasta 52 se prolonga la palabra común contando sus dos extensiones por paso. Es la misma comparación de prefijos usada en [Vigentes](VIGENTES.md).

## Prueba y controles

[AntesDeBajar.lean](AntesDeBajar.lean) formaliza la espera arbitraria a partir de F y del control de pendientes, incluido `caso27`. [La tabla](descenso_radios_20261215.jsonl) conserva padre, [total, sin bajar hasta 52, reunión antes de bajar, empate] y, donde procede, [t, origen, menor, pasos de reunión desde 16, sitio]. El [cálculo por diferencia con signo](control_descenso_radios.py) y el [control físico con dos pendientes](verificar_descenso_radios.py) cotejan todas las filas. El segundo recorre primero las cifras del origen y usa parejas de sitios representativas para las continuaciones.

    python3 -B control_descenso_radios.py --salida . --plazo 36
    python3 -B verificar_descenso_radios.py --salida .
    python3 -B certificar_adelanto.py --ruta . --destino "$directorio/CertificaAdelanto.lean"
    lean "$directorio/CertificaAdelanto.lean"

Para la [certificación](certificar_adelanto.py) usar un directorio temporal y LEAN_PATH con AntesDeBajar y sus dependencias. Lean 4.32.2 verifica las 972 filas con un testigo, su padre, la condición de no descenso hasta el enlace y la prolongación con cualquier espera. Las masas y la identificación de los 972 casos proceden de los dos controles, separados de la prueba. Los axiomas empleados son propext, Classical.choice y Quot.sound.
