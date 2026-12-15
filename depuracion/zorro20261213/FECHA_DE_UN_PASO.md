# Ratón y Leonas · La fecha exacta de una visita de un paso

15 de diciembre de 2026 · [Cota por peso](PREFIJO_EN_PIE.md) · [Fracción enlazada](RECUPERA_FRACCION.md) · [Criterio en Lean](FechaDeUnPaso.lean) · [Los 6800 padres](VEINTIOCHO_UN_PASO.md)

**En todo prefijo que conserva la altura basta un visitante de un solo paso, con el mismo plazo máximo ⌊log₂(3ʷ)⌋+6.** Además se puede decidir exactamente qué fechas permiten ese enlace con espera arbitraria. Bastan la longitud del prefijo, su peso y el resto del sitio alcanzado al dividir por tres. El criterio es para la existencia de una subprogresión del prefijo.

## Qué se fija y qué se puede elegir

Usamos T en positivos con x/2 si x es par y (3x+1)/2 si es impar. El reloj continúa tras llegar a 1. El peso w es el número de entradas impares de los tiempos 0,…,h−1. Se parte de r≥1 y una clase n=r+9·2ʰt que se mantiene al menos a la altura inicial hasta h en todos sus términos. Fijamos c=Tʰ(r) módulo 3, común a toda la clase.

Sea H=h+d≥2 con d≥0. Se pregunta si existe un índice inicial i≥0 tal que para N=r+9·2ʰi se tenga

* para todo u≥0, un menor positivo m+Bu se reúne en un paso con N+9·2ᴴu en el corte H del origen,
* para cada K≥0, alguna subprogresión de ésta conserva la altura hasta H+K.

En la segunda condición se puede escoger otro resto de u módulo 2ᴷ para cada K. Se permiten comienzos en una cola de la clase. La primera condición permanece en la subprogresión elegida.

## Un criterio necesario y suficiente

Probar los números v de impares añadidos. Con W=w+v debe cumplirse

    2ᴴ ≤ 3ᵂ,           2·3ᵂ < 3·2ᴴ,

y además una de estas condiciones.

* Si v=0 se exige c≡2^(d+1) módulo 3.
* Si v≥1 se exige v+2≤d.

A fecha fija hay a lo sumo un candidato W porque al aumentar W en una unidad la potencia se triplica. En particular H tiene que ser ⌊log₂(3ᵂ)⌋. La segunda desigualdad descarta algunas de esas fechas.

### El entero que ya tenemos delante

Supongamos que N sigue arriba y escribamos X=Tᴴ(N). Si T(m)=X con 0<m<N, el menor debe ser impar porque la mitad de un menor estaría por debajo de N. De aquí sale una prueba **para ese N concreto**, que no requiere poder prolongar sus cifras.

    Existe tal m  ⇔  X≡2 módulo 3 y 2X≤3N.
    En ese caso m=(2X−1)/3.

La última entrada del origen es par. Si fuese impar, por la inyectividad de T sobre impares sería precisamente m, en contra de la altura. La penúltima también es par, pues un impar seguido de una mitad deja un sitio congruente con 1 módulo 3. En particular, cuando se añade al menos un impar, se necesitan dos pares más. Cuando todos son pares, 2ᵈX=Tʰ(N), lo que obliga a la condición sobre c.

Para la progresión completa, conservar la altura obliga a 2ᴴ≤3ᵂ. El orden del menor obliga a 2·3ᵂ≤3·2ᴴ al comparar pendientes. La igualdad es imposible para H≥2. Si se cumplen las desigualdades y el resto es el debido, avanzando lo necesario en la progresión ya se tiene 2X≤3N. El paso B del menor es 6·3ᵂ. La diferencia entre el origen y el menor crece con el índice.

### Una realización de cada fecha permitida

Si v=0 se toman d pares. Al final hay altura suficiente y todos los cortes anteriores están más altos. Para v positivo, con I para impar y P para par, se elige la palabra

    I^(v−1) P^(d−v−2) I P P.

Justo antes del último impar la pendiente es 8/3 veces la final. Esa altura y la final bastan para controlar todas las intermedias. El último impar y las dos mitades dejan el sitio final congruente con 2 módulo 3. Cada palabra fija una clase del parámetro, pues las pendientes de los sitios al mover el índice son impares. Una vez alcanzados el resto y el orden se usa [la prolongación de la espera](ANTES_DE_BAJAR.md).

## Por qué siguen bastando seis cifras

Poner J=⌊log₂(3ʷ)⌋. Se toman J−h mitades. La pendiente a=3ʷ/2ᴶ queda entre 1 y 2, sin llegar a 2. Elegir s mínimo tal que a(3/2)ˢ≥4. Se tiene s=2, 3 o 4, con los siguientes intervalos exactos.

| Pendiente a | s | Palabra tras J | Sitio en J |
|---|---:|---|---|
| 16/9 ≤ a < 2 | 2 | IIPP | 3 módulo 16 |
| 32/27 ≤ a < 16/9 | 3 | IIIPP | 23 módulo 32 |
| 1 ≤ a < 32/27 | 4 | IIIIPP | 15 módulo 64 |

El corte H=J+s+2 da pendiente final en [1,3/2). La elección de s obliga a la cota superior estricta. El [ejemplo de 3+72t](PREFIJO_EN_PIE.md#por-qué-cinco-no-bastan) excluye cinco incluso admitiendo cualquier reloj del menor. En el caso de igualdad N=1947 se llega a 2774 en nueve pasos. El menor 1849 lo alcanza en uno.

[VisitaEnUnPaso](VisitaEnUnPaso.lean) prueba la lectura física, la fórmula afín en la cola y la cota de seis. [FechaDeUnPaso](FechaDeUnPaso.lean) demuestra la equivalencia completa en `RamaImpar.VisitaUno.fecha`. Lean 4.32.2 usa a lo sumo propext, Classical.choice y Quot.sound. Véase [la comprobación y el contraste de fechas](VEINTIOCHO_UN_PASO.md#comprobación).
