# Ratón y Leonas · La entrada que sigue a PI

15 de diciembre de 2026 · [Los 1544 prefijos de un lado](PREFIJOS_PIP.md) · [Cuatro entradas más](CUATRO_ENTRADAS_PIP.md) · [Prueba de la exclusión](SalidaSinDerecha.lean)

**En las 1544 progresiones de tipo I, si desde el corte 20 se leen a≥1 impares y luego PI, sólo hay F en el paso siguiente cuando a=1 y la nueva entrada es par.** En ese caso el origen baja en 24. En los demás sigue faltando la visita afín, aunque más adelante podría conseguirla.

## Fijar el sitio que falta

En positivos, T(x)=x/2 en pares y (3x+1)/2 en impares, continuando tras 1. El peso cuenta las entradas impares desde cero. Se exige [F](TRES_PASOS_MAS.md#convención-y-límite), con un visitante menor y coste a lo sumo 9·2ᴴ en H. Fijar b, el primer PIPI de la [fila](prefijos_pip_20261215.jsonl), y n=b+9·2²⁰t, t natural. Escribir

    X=T²⁰(n),   X+1=2ᵃ·3z,   z impar,   h=20+a,
    Y=Tʰ(n)=3^(a+1)z−1=4q+2,   V=T²(Y)=3q+2.

En h, el peso es 13+a. En h+2 es 14+a. [SinDosRacha](SinDosRacha.lean) permite excluir el centro y el lado derecho durante la racha mediante un solo control por fila. [SalidaSinDerecha](SalidaSinDerecha.lean) excluye F hasta h+2, incluida la salida PI.

Si V es par, V/2 es 1 módulo 3. Una llegada de reloj positivo a V/2 habría pasado antes por V. En el reloj cero hace falta 3^(16+a)≤9·2^(23+a), posible sólo en a=1. En este caso V/2=(9(X+1)−2)/16 es menor que n por 9(X+1)≤16n.

Si V es impar, llamar Z=(3V+1)/2. Una llegada por el impar V ya estaba excluida. La otra entrada a Z obliga a pasar por 2Z y, como 2Z≡1 módulo 3, por 4Z. Por el coste no se puede detener el retroceso con reloj cero. Los dos predecesores posibles de 4Z son

    (8Z−1)/3=3Y+3,      8Z=9Y+10.

Un múltiplo de tres no admite una llegada con impares, y sin impares el primer sitio cuesta demasiado. Sólo queda 9Y+10 en el corte h con exponente 17+a. Véase [necesitaNueve](TerceraEntradaPIP.lean).

## Por qué bastan tres longitudes cortas

El coste obliga al visitante de ese sitio a tener a lo sumo seis pares y al menos siete impares. En efecto, h≥21 y p=h−3. Con sólo seis impares o menos, aun sin pares, el coste sería al menos 2⁶·3^(h−9)>9·2ʰ. Con siete pares o más, al sustituir los factores de tres por doses se supera el mismo límite.

Para a≥4 el objetivo 9Y+10=1+3^(a+3)z vale 1 módulo 3⁷. El [árbol de restos](SeisParesSieteImpares.lean) sólo necesita buscar los últimos siete impares admitiendo seis pares. Una inversión par duplica el resto y gasta un par. La impar exige resto 2 módulo 3 y cambia y en (2y−1)/3, consumiendo una cifra ternaria. Desde 1 ningún recorrido alcanza siete impares. Para a=1,2,3 se comprueba [el sitio concreto](NueveMasDiez.lean) en la clase que fija todos los impares requeridos. Las demás posiciones de esa clase quedan cubiertas mediante el traslado del visitante.

## Alcance formal

Lean 4.32.2 comprobó las 1544 filas generadas de la tabla tipo I y la segunda tabla de tres controles por fila. Las dos tablas usan propext. La conclusión conjunta `RamaImpar.PIP.tercera` usa propext, Classical.choice y Quot.sound en `#print axioms`. La selección de las 1544 filas y su cruce con los demás padres se contrastan en [los dos conteos](PREFIJOS_PIP.md#evidencia). No se formaliza en Lean la cobertura por densidades.

Compilar en orden [BaseSalidaPIP](BaseSalidaPIP.lean), [SinDosRacha](SinDosRacha.lean), [SalidaSinDerecha](SalidaSinDerecha.lean), [SeisParesSieteImpares](SeisParesSieteImpares.lean), [NueveMasDiez](NueveMasDiez.lean) y [TerceraEntradaPIP](TerceraEntradaPIP.lean) con sus dependencias. En un directorio temporal incorporado a LEAN_PATH, usar los generadores de [filas](certificar_prefijos_pip.py) y [longitudes cortas](certificar_tercera_pip.py).

    python3 -B certificar_prefijos_pip.py --ruta . --destino "$directorio/FilasPIP.lean"
    python3 -B certificar_tercera_pip.py --destino "$directorio/TerceraPIP.lean"
    (cd "$directorio" && lean -s 65536 -j 1 -o FilasPIP.olean FilasPIP.lean && lean -s 65536 -j 1 TerceraPIP.lean)

La primera tabla tarda varios minutos. La [verificación física](verificar_tercera_pip.py) emplea inversas y sigue otras tres entradas después de la estudiada aquí.
