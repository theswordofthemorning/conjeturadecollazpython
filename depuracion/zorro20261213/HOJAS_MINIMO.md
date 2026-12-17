# Ratón, Leonas, Cigarras y Vicuñas · Dos hojas a la izquierda y tres a la derecha

16 de diciembre de 2026 · C143, B134 y A133 · [HojasMinimo](HojasMinimo.lean) · [AislarMinimo](AislarMinimo.lean) · [CotasAlcanzadas](CotasAlcanzadas.lean) · [Evidencia](evidencia_barrera.txt)

En Red(L,H) con T positivo, todo código v>0 admitido sin conexión a un elegido menor tiene **a lo sumo dos hojas iniciales si es izquierdo y tres si es derecho**. Las hojas iniciales son las bajadas desde el origen sin dar primero pasos de T. La restricción a mínimos es esencial para estas constantes, como muestra la [familia anidada](MARCAS_ANIDADAS.md).

## De tres a cuatro hojas

Sea a un valor que [respeta el mínimo](PISO_MINIMO.md). Si tiene al menos tres hojas, en la [primera separación](RAMAS_MINIMO.md) c→b quedan al menos dos en b. Su siguiente separación d cumple d≥4v+1. Como b≡1 módulo tres, 2d≤b. Hay tres casos.

* Con 2b=c se obtiene c≥16v.
* Si b es impar, 8d≤3b+1 y 4b≤3c+1 dan 9c≥128v+25.
* En el caso restante c≥12v+5 y c≡8 módulo nueve.

En todos c≥12v+1. Para a=9(v/2)+2 a la izquierda, a≤12v, imposible.

Si a tiene al menos cuatro hojas, quedan al menos tres en b, así que d≥12v+1. Para el lado derecho 2a≤81v y a≡2 módulo nueve. Con 2b=c, c≥4d>a. Si b es impar, 32d≤9c+7, también imposible. En el último caso c≠a por su residuo y 4c≤3a+1. Pero 2d≤b y 4b≤3c+1 implican 8d≤3c+1, de nuevo imposible. El argumento cubre cualquier H y no acota por dos o tres la unión acumulada hasta H.

## Ejemplos certificados

| v | L | H | Origen | Hojas |
|---:|---:|---:|---:|---|
| 766 | 384 | 0 | 3 449 | 2 299, 2 587 |
| 219 | 110 | 0 | 8 849 | 1 659, 1 867, 5 899 |

En Lean se determina cada conjunto por las ramas reales. Para excluir los demás códigos se amplían las posibles rutas permitiendo siempre la división entera por dos. Se corta por debajo de la menor hoja objetivo y, al agotar la profundidad, se acepta cautelarmente cualquier valor restante sobre el umbral. Aun así ningún otro lado puede tocar esas hojas. La pertenencia al conjunto formado por el origen y sus hojas se conserva por cada incidencia y por todo camino. Los dos certificados finitos se evalúan en el núcleo de Lean. El [control independiente](CONTROL_BARRERA.md) enumera los otros lados por las bajadas originales.
