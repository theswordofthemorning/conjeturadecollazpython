# Gatas y Leonas · Cuánto hay que subir para fusionarse

14 de diciembre de 2026 · [El Zorro](RECORRIDO.md) · [Prueba Lean](AlturaVecinas.lean) · [Ejemplos](evidencia_altura.txt) · [Optimalidad del 16](TERNAS.md)

**Si el menor de dos vecinos conserva su altura inicial hasta una fusión equilibrada, alguno de los dos alcanza al menos 8n+4. Si antes no vuelven a ser vecinos con pesos iguales, el derecho alcanza al menos 16n+10.** El segundo coeficiente es óptimo. [Franjas](FRANJAS.md) mejora el primero y prueba su valor exacto. La prueba vale sin limitar la diferencia de pesos, el tamaño del estado, el número de divisiones compartidas o el plazo.

## Qué se mide

Para n≥1 se itera T(x)=x/2 en los pares y T(x)=(3x+1)/2 en los impares, aun después de 1. En el instante i sean x=Tⁱ(n), y=Tⁱ(n+1), con pesos p,q iguales a las cantidades de impares en los tiempos 0,…,i−1 de cada lado. En H se pide x=y y p=q. Se supone x≥n en 0≤i≤H.

- [ocho](AlturaVecinas.lean) da max(x,y)≥8n+4 en algún instante hasta H, permitiendo todos los retornos.
- [dieciseis](AlturaVecinas.lean) da y≥16n+10 en algún instante hasta H bajo una condición más débil que prohibir retornos. Basta que en cada i<H donde p=q e y=x+1 se cumpla x<2n. Es la condición `Relevo`. El caso i=0 la cumple.
- [separacion](AlturaVecinas.lean) conserva x<y a pesos iguales mientras se respeten las condiciones y los techos estrictos correspondientes.

Importan el reloj común y el balance. Una visita a un menor o una reunión a relojes distintos puede darse sin esa subida. Los umbrales se aplican a enteros concretos. La [primera observación](SIETE.md) se hizo con pendientes sobre clases completas. El mismo orden permite forzar una [visita de un paso antes de la fusión](UN_PASO.md#antes-de-la-fusión) bajo M<12n+8.

## Por qué aparece 16

Se intenta mantener y<16n+10. El invariante `Orden` de Lean tiene cuatro casos, comprobados sólo con las dos ecuaciones de T y el hecho de que tras algún impar el sitio es unidad módulo tres.

| Pesos | Información que se conserva |
|---|---|
| p=q | x<y. Si y=x+5 entonces x<8n. |
| p>q | x<3^(p−q)y y 3∤x. |
| q=p+1 | y=3x+c con c≥4 y 3∤y. Para c=4 se tiene x<2n, para c=7 se tiene 3x+2<8n y para c=8 se tiene x<4n. |
| q=p+2 | y=9x+c con c≥8 e y≡2 módulo 3. Para c=11 se tiene 3x+1<4n. |

El origen está en el primer caso. Como x≥n, en el último caso un paso con entrada izquierda par exigiría x≥2n y por tanto y≥18n+8, incompatible con el techo. Por eso el lado derecho no llega a acumular tres impares de ventaja. La ventaja del izquierdo se trata por una desigualdad válida a cualquier profundidad.

El punto delicado del paso inductivo es impedir que c baje de 4 cuando q=p+1. Una división simultánea desde c=4 exigiría x≥2n. Para impedirla se siguen hacia atrás dos posibilidades.

1. Si se llegó a c=4 dividiendo a la vez, antes se tenía c=8. Para alcanzar allí x≥4n por un paso mixto desde pesos iguales se habría necesitado una distancia cinco con x≥8n. Esa distancia exige que la entrada derecha haya sido par. La alternativa 11 daría una distancia múltiplo de tres y la otra mixta exigiría x anterior múltiplo de tres a peso positivo. Así el derecho anterior habría alcanzado al menos 16n+10. Las otras llegadas a c=8 quedan excluidas por el techo o por divisibilidad.
2. Si se llegó desde dos impares de ventaja derecha, antes se tenía c=11. A su vez llegar allí obliga a pasar por c=7 con un impar de ventaja. En este último estado y es el resultado de dividir por dos, de modo que 3x+2<8n. Se transporta la desigualdad hasta c=4. En [las dos familias con distancia siete](SIETE.md) la rama que rompe esta barrera da exactamente yᵢ=16xᵢ₊₄+10.

El caso inicial de distancia uno merece atención. Si el izquierdo divide por dos, necesita x≥2n antes de dividir para no bajar. `Relevo` lo excluye. [derecha](AlturaVecinas.lean) comprueba los cuatro tipos de paridad en cada fila, incluidos los extremos enteros de las desigualdades. En la fusión sería necesaria la primera fila, que conserva la distancia estrictamente positiva.

## Qué cambia cuando hay retornos

Bajo los dos techos x,y<8n+4 se obtiene `Relevo` por inducción conjunta. [apretar](AlturaVecinas.lean) añade estas cuatro restricciones.

| Situación | Cota |
|---|---|
| p=q, y=x+1 | x<2n |
| p=q, y=x+2 | x<4n |
| p=q+1, x+1=3y | x<4n |
| p=q+1, x+2=3y | x<8n |

Por ejemplo, una vuelta a y=x+1 por división conjunta viene de distancia dos. La otra posibilidad viable viene de x+1=3y con un impar más en el izquierdo. En ambos casos el nuevo izquierdo es la mitad de un número menor que 4n. El argumento usa las alturas de los dos lados.

Hay un límite concreto a la mejora. Para n=70170707239390476756737019 se vuelve a vecinos con pesos iguales en 83, con el izquierdo ya por encima de 2n. La primera fusión llega en 88, con peso 56. El izquierdo nunca baja de n y los dos sitios permanecen por debajo de 8,11n. [El cálculo](control_altura.py) verifica además una pendiente máxima 531441/65536 en la clase entera. Por transporte afín todos sus levantamientos conservan las desigualdades, pues el representante mínimo ya las cumple. La [prueba por franjas](FRANJAS.md) cierra el intervalo entre 8 y 531441/65536. El segundo valor es el ínfimo exacto y este ejemplo alcanza la cota afín óptima.

## Reproducción y límites

Con los módulos de [Reinicios](REINICIOS.md) en LEAN_PATH, ejecutar desde esta carpeta

    lean AlturaVecinas.lean
    python3 -B control_altura.py --hasta 220 --tabla siete_20261214.jsonl

Lean 4.32.2 verifica las dos cotas y la separación. Las tres consultas de axiomas sólo dan propext, Classical.choice y Quot.sound. El testigo de 88 y la optimalidad del coeficiente 16 son independientes de la prueba formal de necesidad. No se deduce que unos vecinos arbitrarios se fusionen.
