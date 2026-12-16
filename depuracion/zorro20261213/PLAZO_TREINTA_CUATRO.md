# Ratón, Leonas, Cigarras y Vicuñas · Primer plazo del grafo en una progresión

16 de diciembre de 2026 · [Grafo](GRAFO_ANTERIORES.md) · [Enlace en 34](PasoTreintaCuatro.lean) · [Verificador](CertificarPrefijo.lean) · [Pruebas en Lean](PlazoTreintaCuatro.lean) · [Evidencia](evidencia_treinta_cuatro.txt)

**El primer pendiente en la franja h=20 al plazo 6h/5 se resuelve en 34 pasos por extremo.** La misma fecha es óptima para el grafo en toda la progresión k=1048579+2³⁷·3¹⁴t con t natural, incluido cero.

## Qué significa óptimo

T actúa en los positivos por n/2 en pares y (3n+1)/2 en impares, incluso al pasar por 1. Los dos sitios son x=9k+2 e y=81k+20. Se usa el [grafo de reuniones anteriores](GRAFO_ANTERIORES.md#regla-y-orden-de-las-operaciones) con hasta H pasos de T por cada extremo de cada índice l≤k. Al decidir k se admiten sólo las reuniones de índices l<k. La prueba se completa si las dos componentes coinciden o si cada una contiene un z>0 con 12(z+1)≤x.

Se certifica la primera H con alguna de esas dos condiciones. En la progresión, para todo H<34, el lado de y queda aislado de x y de los dos extremos de cada consulta anterior, y no alcanza el corte. Para H=34 ambos lados alcanzan el corte en sus respectivas componentes. Bajo la hipótesis de inducción esto demuestra la existencia de una reunión física de x e y. Sus tiempos efectivos pueden exceder 34. Sólo el primer término de la progresión pertenece a la franja h=20. El plazo se mantiene fijo al variar t.

## La entrada nueva

La suficiencia vale en una clase más amplia. Para todo u≥0 poner

    k=1048579+2³⁷u,       l=567512+64·3¹⁹u,       p=9l+2.

Se cumple l<k. Los cuatro recorridos del primer término tienen pesos 5,2,20 y 1 respectivamente. Al trasladarlos se obtiene

    T¹²(x) = 559874 + 3⁵·9·2²⁵u,
    T⁶(p) = 718258 + 81·3¹⁹u,
    T³⁴(y) = T³(81l+20) = 17238185 + 648·3²⁰u.

Los dos primeros valores cumplen el corte al comparar constantes y coeficientes. El segundo extremo de l conecta con y en el tercer valor. La hipótesis de reunión en l lleva al corte de p. Esta es una única consulta menor. En la subclase u=3¹⁴t, el teorema plazo comprueba que ninguna cadena del grafo puede anticiparla.

## Cómo se certifica la ausencia de contacto

Fijar k=K+Pu para todo entero u≥0. Se comprueban dos familias.

| H | K | P | Resultado |
|---|---|---|---|
| 24 | 1048579 | 2²⁴·3⁸ | y aislado y sin corte |
| 33 | 1048579 | 2³⁷·3¹⁴ | y aislado y sin corte |

Desde y, la trayectoria hasta H se escribe sitio por sitio como a+bu. Al avanzar, si b es par, la nueva constante es T(a) y el coeficiente es b/2 si a es par, 3b/2 si es impar. Se exige 9K+2<12(a+1) y 9P≤12b. En cada sitio se inicia una búsqueda con d=H pasos inversos disponibles. El [verificador](CertificarPrefijo.lean) aplica las siguientes reglas.

* Si 2ᵈ(a+1)>3ᵈ(81K+20) y 2ᵈb≥3ᵈ·81P se descarta toda la rama. Un visitante admisible A cumple A+1≤81k+20 y Tʲ(A)+1≤(3/2)ᵈ(A+1) para j≤d.
* En cada valor restante se descartan los extremos 9l+2 para l≤k y 81l+20 para l<k, comparando los dos coeficientes o mostrando incompatibilidad de residuos con un divisor de 9 o de 81. La primera exclusión incluye el propio x.
* Si quedan pasos, el predecesor par es 2a+2bu. Se exige 3∣b para la otra rama. El predecesor impar sólo existe si a≡2 módulo 3 y vale (2a−1)/3+(2b/3)u. Se usa d−1 en ambos.

Los lemas certificado y lectura prueban la validez de las comprobaciones para todo u. El lema falla usa [la invariancia de la componente](AislarDerecha.lean) para cualquier plazo menor o igual al verificado. Las pruebas prueba24 y prueba33 se evalúan con el núcleo de Lean. Los dos resultados booleanos no requieren axiomas. El teorema plazo depende de propext y Quot.sound.

## Por qué importan las cifras ternarias

Manteniendo el exponente binario de cada fila, quitar una cifra ternaria ya permite un contacto. Los dos ejemplos están formalizados.

| H | Potencia de tres reducida | u | k | l | j con Tʲ(81l+20)=y |
|---|---|---:|---:|---:|---:|
| 24 | 3⁷ | 130 | 4769931329539 | 4182870943803 | 22 |
| 33 | 3¹³ | 2627 | 575633716287124799491 | 472704494379613647867 | 33 |

Así, entre las progresiones con K y potencia binaria fijados, cada exponente ternario de la primera tabla es mínimo para garantizar el aislamiento de y. Un contacto aislado en los ejemplos de borde puede dejar pendiente la llegada a la base.

## Reproducción y límite

Con [las dependencias hasta AislarDerecha](RACHA_DERECHA.md#reproducción) en LEAN_PATH y D el directorio de objetos también incluido allí, ejecutar

    lean --version
    for f in PasoTreintaCuatro CertificarPrefijo PlazoTreintaCuatro
    do
        lean -o "$D/$f.olean" "$f.lean" || exit 1
    done
    python3 -B control_treinta_cuatro.py --base 1048579 --plazos 24 33

[La verificación independiente](control_treinta_cuatro.py) prescinde de la poda por altura. Resuelve la congruencia con el máximo común divisor y separa la subclase que permite una preimagen impar cuando el coeficiente deja de ser múltiplo de tres. Recorre 212 979 y 3 632 204 nodos con multiplicidad, respectivamente. En la segunda clase usa una partición adicional.

La [barrera de la racha impar](RACHA_DERECHA.md) requiere 9∣k. Aquí k≡7 módulo 9 y se usan las paridades efectivas, incluidos los tramos pares. Sigue abierta la cobertura de los demás pendientes del plazo 24. El siguiente cruce debe separar el primer contacto de y, el primer corte del extremo opuesto y el primer éxito del grafo para cada k de la franja.
