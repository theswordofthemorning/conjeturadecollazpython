# Ratón, Leonas, Cigarras y Vicuñas · Longitud lineal en los bits del origen y el plazo

16 de diciembre de 2026 · C134, B125 y A124 · [LongitudVentana](LongitudVentana.lean) · [Evidencia](evidencia_ventana_exacta.txt)

Para T positivo, [λ y D](PLAZO_HOJAS.md) satisfacen

    a ≤ 4ᵏ  ⇒  λ(a) ≤ 10k,
    x ≤ 2ᵏ  ⇒  D(x,H)+2 ≤ H+10⌈(k+H)/2⌉+2.

La [lectura de etiquetas](RECONSTRUCCION_HOJAS.md) necesita así O(k+H) pasos ordinarios. La unidad es un paso, sin imputar coste constante a las operaciones sobre enteros de longitud arbitraria.

## Cota entera

Por inducción fuerte existe n con λ(a)≤2n y, salvo n=0,

    3·4ⁿ ≤ 4·3ⁿ·(a−1).

Para cada llamada al hijo b aumentamos n en uno. Se usa 4(b−1)≤3(a−1) y el coste es a lo sumo dos. Si se corta en la racha r≥2, se toma n=r−1 y se usa a−1≥2(2ⁿ−1) con la desigualdad para la potencia en Lean. En el extremo a=1 vale n=0. Como 4⁵≥4·3⁵, si n≥5k+1 se tendría (4/3)ⁿ≥(4/3)·4ᵏ, incompatible con (4/3)ⁿ≤(4/3)(a−1). Esto prueba la primera cota incluyendo k=0. T(a)≤2a da la segunda.

## Qué se acota

La longitud incluye las dos posiciones adicionales para leer la última visita. No es una estimación del tiempo de parada de Collatz. También acota el número de índices n distintos leídos y, añadiendo a lo sumo uno, el de hojas. La [familia anidada](MARCAS_ANIDADAS.md) prueba que el orden en bits no se puede reducir para una enumeración explícita general, incluso con H=0.
