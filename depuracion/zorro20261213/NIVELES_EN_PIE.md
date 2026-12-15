# Ratón y Leonas · Los 6800 padres admiten un enlace antes del descenso

15 de diciembre de 2026 · [Ocho niveles](SALIDA_OCHO.md) · [Esperas arbitrarias](ANTES_DE_BAJAR.md) · [Teorema general](PREFIJO_EN_PIE.md) · [Evidencia](evidencia_adelanto_niveles.txt)

**Para cada uno de los 6800 padres hay un origen n y un plazo H≤50 con esta propiedad. Para cada K≥0 se puede escoger una progresión infinita de ese padre que tiene reducción a un menor en H y no baja del propio origen durante los primeros H+K pasos.** El plazo H se elige antes de K. Las cifras de la progresión pueden depender de K.

El teorema `RamaImpar.Niveles.todos` generado por [certificar_niveles.py](certificar_niveles.py) lo verifica en Lean 4.32.2. Comprueba además la igualdad de la lista de padres con [QuinceMenos.pendientes](QuinceMenos.lean). La prueba usa propext, Classical.choice y Quot.sound. La igualdad de listas se verifica sin axiomas. Se conoce así una subclase con ventaja en cada padre. Falta enlazar todos los orígenes.

## Dos relojes y una condición de altura

Se mantiene T en positivos, (3x+1)/2 para el impar y x/2 para el par, continuando por 1. Fijar n=r+589824t y escribir T¹⁶(n)+1=2ˢq con q impar. El peso inicial es w, número de entradas impares de los primeros 16 pasos. Para un [nivel disponible](vecinos_20261215.jsonl) k≤s hay un menor que en j pasos llega a 2^(s−k)q−1. Elegir z=3^(s−k)q−1 módulo 2ᴸ. Se exige que z y Y=3ᵏ(z+1)−1 se reúnan en L pasos y que el peso del primero supere en k al del segundo. El parámetro es realizable porque tras fijar s cifras quedan pendientes impares.

Para no bajar en ningún prefijo restante se necesita y basta que

    3^(w+s+peso_i(Y)) > 2^(16+s+i)     para i=0,…,L.

Se comprueban también los 16 primeros pasos. Entre 16 y 16+s hay sólo impares. El origen y el visitante se encuentran en H=16+s+L y J=j+s−k+L. La igualdad de pesos corregidos por k permite trasladar la reunión. Tras fijar la clase, [la regla de espera](AntesDeBajar.lean) impone los K pasos extra.

## Plazos mínimos entre los ocho niveles

| H | 19 | 26 | 27 | 29 | 31 | 34 | 35 | 37 | 39 | 42 | 45 | 48 | 50 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Padres | 1915 | 200 | 55 | 1135 | 1710 | 90 | 10 | 319 | 1176 | 10 | 113 | 57 | 10 |

Con un testigo H ya obtenido, todo candidato que lo mejore debe tener L≤H−16−k porque s≥k. Se han agotado incluso los empates. Se examinan primeras reuniones con peso corregido. Una reunión posterior de la misma clase mantiene la anterior y añade condiciones de altura, por lo cual no puede mejorarla. Para los diez últimos padres sólo queda el nivel ocho, con w=15, s=13, L=21 y z=2091214 en la selección de menor L. Se comprobaron posibilidades hasta L=26. El valor 50 es mínimo como plazo común en esta regla, incluida la condición de altura. Otras reglas podrían dar uno menor.

Los diez padres son 32767, 114687, 163839, 180223, 229375, 311295, 360447, 376831, 507903 y 557055. El [archivo por padre](adelanto_niveles_20261215.jsonl) guarda [r,w,k,s,L,z,n,menor,H,J,sitio].

## Reproducción

El [primer control](control_adelanto_niveles.py) abre el árbol de paridades hasta la primera reunión equilibrada por k. El [segundo](verificar_adelanto_niveles.py) recorre todos los restos pares a los plazos máximos y reconstruye las primeras fechas por dos tablas de iterados. Los dos comparan los testigos físicos. La minimalidad se apoya en estos controles enteros.

    python3 -B control_adelanto_niveles.py --salida . --plazos 2 13 12 19 18 23 25 26
    python3 -B verificar_adelanto_niveles.py --ruta . --pendientes pendientes.txt
    python3 -B certificar_niveles.py --ruta . --pendientes pendientes.txt --destino "$directorio/CertificaNiveles.lean"
    lean -s 65536 "$directorio/CertificaNiveles.lean"

Usar NumPy y [la lista en el orden de Lean](RAMA_IMPAR.md#reproducción). Para la última orden usar un directorio temporal y LEAN_PATH con AntesDeBajar y sus dependencias. La comprobación de la lista completa requiere memoria adicional.
