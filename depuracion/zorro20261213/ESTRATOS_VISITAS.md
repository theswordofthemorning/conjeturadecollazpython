# Ratón, Leonas, Cigarras y Vicuñas · La anticipación y el descenso a cinco fechas

16 de diciembre de 2026 · C129, B120 y A119 · [Evidencia](evidencia_extremos.txt)

## Volver al 98,99 %

Usar [el corte del censo](CONTROL_EXTREMOS.md) para T positivo, h=13…21, L=2^(h+1), H=⌊6h/5⌋. Contar una vez por componente con mínimo elegido w en [L,2L). Se pregunta si el mismo w desciende en Red(L,H+5) a un elegido menor. Bajar de franja exige además que el destino sea menor que L. Se recuperan 41 011 bajadas de franja entre 41 429 descensos. De ellas 40 445 llegan a la componente de 1.

Separar por dos datos del corte inicial. A es el número de etiquetas propias de w que anticipan visitas posteriores a H+2. Se obtiene de [Tᴴ del origen](LECTURA_CORTE.md). La otra clasificación distingue un solo lado entre todos los códigos, varios lados con la misma última etiqueta que la huella de w y varios lados que hacen avanzar esa última etiqueta en la órbita de w. En las dos últimas categorías puede haber otros terminales ajenos a la órbita del mínimo.

| Situación de w | A | Mínimos | Descienden | Bajan de franja | A la base |
|---|---:|---:|---:|---:|---:|
| Aislado | 1 | 80 328 | 27 938 | 27 668 | 27 314 |
| Aislado | ≥2 | 27 153 | 3 974 | 3 904 | 3 826 |
| Varios, mismo extremo | 1 | 13 938 | 5 212 | 5 172 | 5 108 |
| Varios, mismo extremo | ≥2 | 5 730 | 1 255 | 1 246 | 1 226 |
| Varios, extremo posterior | 1 | 8 748 | 2 385 | 2 362 | 2 325 |
| Varios, extremo posterior | ≥2 | 2 297 | 665 | 659 | 646 |

## Qué se mantiene por altura

Entre los aislados la tasa de descenso es 34,78 % con A=1 y 14,64 % con A≥2. Entre varios lados sin avance del extremo es 37,39 % frente a 21,90 %. En ambos grupos la primera tasa supera la segunda en las nueve alturas por separado. Cuando otros lados adelantan el extremo, las tasas agregadas son 27,26 % y 28,95 %. La primera es mayor en cuatro de nueve alturas y es menor en las cuatro últimas.

[El cálculo por estratos](estratos_visitas.py) compara las fracciones con enteros y conserva [cada denominador](estratos_20261216.txt). [El otro cálculo](control_extremos_visitas.py) da por separado los totales de los seis grupos. Ambos utilizan los mismos datos de base y destino. No se supone independencia entre alturas, ni se identifica una causa por comparar estas proporciones. Los 11 045 mínimos cuyo extremo avanza son un grupo donde la información individual pierde capacidad de separar los descensos. La siguiente prueba es sustituir el extremo propio por el de la componente y conservar la fecha del primer contacto respecto de H+5.
