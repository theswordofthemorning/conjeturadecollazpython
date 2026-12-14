# Qué tendrían que cubrir las diferencias 33 y 153

[La segunda imagen de R y la rama de 20](SEGUNDA_IMAGEN.md) · [Plazos con todos los saltos](RELOJES_LIBRES.md)

[Salida de las imitaciones](SALIDA_INDICE.md) · [Familia P](FAMILIA_VEINTE.md) · [Ventana de siete](SIETE_RELOJES.md) · [Control modular](control_enlace_salida.py) · [Evidencia](evidencia_enlace_salida.txt)

## Una pregunta equivalente a Collatz

Usamos el mapa T que divide al par por dos y envía el impar n a (3n+1)/2. El símbolo ∼ indica que las órbitas se reúnen con relojes independientes no negativos. Para k≥0 tomemos

    P(k)=27k+20,   R(x)=9x+2,
    U(k)=36k+27,   V(k)=3U(k)=4P(k)+1=108k+81,
    E_g(v)  ⇔  v−1 ∼ 3^g v−1.

**Teorema.** Cada una de las siguientes condiciones equivale a que todos los positivos lleguen a 1.

- Para todo k, E₃₃(U(k)) o E₁₅₃(U(k)). Basta una de las dos para cada k.
- Para todo k, P(k)∼R¹⁶(P(k)) o P(k)∼R⁷⁶(P(k)).
- Para todo k, E_g(U(k)), con cualquier g≥2 fijado de antemano.

También se puede pedir E_g(V(k)) con cualquier g≥1 fijo. En la familia U, g=1 es una identidad incondicional. [PuentesSalida](PuentesSalida.lean).

En efecto, U(k)≡3 módulo 4, de modo que U(k)−1 y 3U(k)−1 llegan a P(k) en dos pasos. Esto identifica E_(g+1)(U(k)) con E_g(V(k)). Para V≡1 módulo 4, si g es impar entonces 3^g V≡3 módulo 4. Se puede subir un exponente más por la misma igualdad. El exponente par 2d resultante da 3^(2d)V−1=4Rᵈ(P(k)), luego

    E_g(V(k))      ⇔ P(k)∼R^⌈g/2⌉(P(k)),
    E_(g+1)(U(k))  ⇔ P(k)∼R^⌈g/2⌉(P(k)).

Es importante distinguir las dos filas. Aplicar 33 y 153 directamente a V daría saltos 17 y 77.

## La cota puede depender del origen

La [prueba escrita para D fijo](SIETE_RELOJES.md) se complementa con la siguiente variante entera en [CotaRama](CotaRama.lean). Para D≥1 definimos

    C₀=1,   C_(d+1)=23C_d+100,    W(D)=2^(C_D).

Collatz equivale a que **para cada origen x=P(k) exista algún D≥1** tal que en cada posición i<W(D) haya una reunión

    Rⁱ(x) ∼ R^(i+d)(x),    1≤d≤D.

El d puede depender de i, y D de k. W(D) cuenta posiciones de R. No acota los tiempos de T. Es una cota suficiente muy grande. Para D=7 la ventana previa de 2^74 es mucho mejor.

1. Para todo x existe i<W(D) tal que los D+1 valores consecutivos desde Rⁱ(x) hasta R^(i+D)(x) están reunidos. [Dirigir.todos](SieteEnClase.lean), con un bit inicial y pendiente impar 4x+1, proporciona una clase de y=x+2(4x+1)q que reúne los D+1 valores. El [logaritmo modular](ProgresionesMersenne.lean) elige q=(9ⁱ−1)/8 en esa clase. Así y=Rⁱ(x). Esto se obtiene sin suponer encuentros previos en la rama.
2. Si el bloque empieza en i+1 y en i se dispone de cualquier salto entre 1 y D, su extremo está en el bloque. Se incorpora la posición i y se conserva la longitud. Repitiendo se llega a cero y se obtiene x∼R(x).
3. Se aplica el [criterio de P](FamiliaVeinte.lean). La recíproca reúne todas las órbitas en 1.

P es estable por R, pues R(P(k))=P(9k+6). Por tanto si para cada k vale E₃₃(U(k)) o E₁₅₃(U(k)), en cada posición se dispone de un salto de tamaño a lo sumo 76. El mismo argumento sirve para cualquier conjunto finito no vacío de exponentes ≥2. La versión con V y exponentes que pueden variar con la rama se certifica en `cotas_por_rama`.

## Dónde encajan los dos testigos

En la [salida de las imitaciones](SALIDA_INDICE.md) aparecen v−1 y 3^G v−1, con v=3^q n y las combinaciones siguientes.

| c | G | q | Pasos L del testigo | Residuo del testigo módulo 8 | Salto en P |
|---:|---:|---|---:|---:|---:|
|3|153|k−153|256|7|76|
|5|33|k−35|64|3|16|

En esta tabla k es la duración de la imitación. Los dos residuos completos se encuentran en [SalidaTestigos](SalidaTestigos.lean). Si k≥768 y se impone el residuo del testigo, v es múltiplo de 3^615 y tiene resto 3 módulo 4. Por tanto v=U(a) para algún a≥0 con 3^613 dividiendo 4a+3. Ésta es una restricción real de esta construcción. [salida_real](EnlaceSalida.lean).

En cambio, la comprobación de L pasos para el testigo sólo usa v módulo 2^L y se extiende a todos los U(a) en ese residuo. En la fila P da una reunión en L−2 pasos, pues los dos primeros pasos ya conducen a P(a) y a su candidato. De aquí se sigue una visita periódica **en cada rama de P**.

- Para k par, U(k)≡3 módulo 8. Hay una clase de i módulo 2^61 en la que Rⁱ(P(k)) se reúne con su salto 16 en 62 pasos.
- Para k impar, U(k)≡7 módulo 8. Hay una clase de i módulo 2^253 en la que Rⁱ(P(k)) se reúne con su salto 76 en 254 pasos.

En efecto, U(9k+6)=9U(k). Las potencias de nueve recorren la clase prescrita módulo 8 con período 2^(L−3) módulo 2^L. [visita y a_p](EnlaceSalida.lean). El control reconstruye la primera visita **al residuo específico** en 13 ramas. Puede haber encuentros anteriores por otras vías.

## Qué falta

Una visita periódica deja posiciones sin cubrir. Tampoco basta que todos los candidatos de una progresión se reúnan con un mismo origen. La hipótesis de la ventana permite avanzar desde cada posición anterior al bloque, y eso sigue pendiente. Las pruebas no suponen una cota de tiempo para la reunión entre dos números dados.

La reproducción está integrada en [comprobar_ocho.sh](comprobar_ocho.sh). Los tres módulos usan Lean 4.32.2. Las comprobaciones de axiomas sólo dan propext, Classical.choice y Quot.sound.
