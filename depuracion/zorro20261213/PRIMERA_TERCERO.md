# Ratón, Leonas, Cigarras y Vicuñas · Primera fecha global en s+3

16 de diciembre de 2026 · [Umbral del tercer paso](UMBRAL_TERCERO.md) · [Familias](familias_tercero.csv) · [Evidencia](evidencia_tercero.txt) · [Cruce](cruce_tercero_20261216.jsonl)

**Con el reloj del visitante hasta 24, la primera fecha de y alcanzada es s+3 exactamente en 86 clases disjuntas de k.** Suman 4679 residuos en un período común de 459 165 024. La clasificación vale para todo k>0.

## De parejas a índices

Se usa T(n)=n/2 en pares y T(n)=(3n+1)/2 en impares positivos, continuando tras 1. Sea y=81k+20, s=v₂(y+1) y F=3ˢ(y+1)/2ˢ. Se permiten todos los visitantes A=9l+2 con 0≤l≤k o A=81l+20 con 0≤l<k. El primer reloj recorre la órbita de y y el segundo recorre de j=0 a 24 en cada visitante. Se pregunta por la menor fecha i para la que existe cualquier igualdad Tⁱ(y)=Tʲ(A).

En s+3, una primera igualdad exige una [entrada por el otro predecesor](UMBRAL_TERCERO.md#qué-se-cuenta). Las 92 filas de parejas dan 90 clases de índices. Para reconstruirlas, tomar las columnas base_k y paso_k del [CSV](familias_tercero.csv) como resto y módulo y quitar estas dos filas.

| Resto | Módulo | Contenida en la clase de resto | Módulo |
|---:|---:|---:|---:|
| 5822144 | 38263752 | 153440 | 1417176 |
| 18293362 | 38263752 | 1287250 | 1417176 |

La contención se comprueba por sustitución con parámetros 4+27t y 12+27t respectivamente. Las dos filas suprimidas siguen siendo válidas como parejas de visitante y reloj. Las otras 90 son disjuntas dos a dos porque sus restos difieren módulo el máximo común divisor de los módulos correspondientes. [ClasesTercero](ClasesTercero.lean) prueba la proyección en ambos sentidos.

## Cuatro anticipaciones

En las siguientes cuatro clases de las 90 se visita y en el paso cero con j=19. La tabla da las bases para k=r+38263752t y l=b+37748736t.

| r | b |
|---:|---:|
| 18087488 | 17844037 |
| 28759400 | 28372309 |
| 29848880 | 29447125 |
| 31883408 | 31454269 |

Para cada fila T¹⁹(81b+20)=81r+20 con peso 12. Al desplazar l en 72·2¹⁹t el destino aumenta en 81·72·3¹²t. Así el mismo testigo sirve en toda la clase y se conserva l<k.

## Por qué las otras 86 son primeras

En cada clase restante k=r+Mt, s y q están fijos por los [tres casos](UMBRAL_TERCERO.md#las-92-filas). Una visita en cualquier i≤s+2 y j≤24 daría una visita en s+2 con reloj j+s+2−i≤s+26, avanzando ambas trayectorias por igual.

Poner L=3ˢq. Como 4T^(s+2)(y)+1=qF, se puede excluir de una vez todo lo anterior iniciando la búsqueda inversa en

    81LMt + L(81r+21) = 2ˢ·4·Tⁿ(A) + 2ˢ,     0≤n≤s+26.

El [certificado de ausencia](AusenciaTercero.lean) da árbol sin hojas en las 86 clases con este plazo ampliado. La prueba sólo requiere que toda solución produzca una hoja. [OrdenTercero.caracterizacion](OrdenTercero.lean) combina las ausencias, las cuatro anticipaciones y la existencia de una entrada en s+3.

**Cuenta por período.** Para P=459165024 cada módulo M divide P y cada clase cubre P/M residuos. La suma sobre las 90 clases es 4727. Las cuatro anticipaciones retiran 4·12 residuos y quedan 4679. Lean verifica la disjunción modular, las divisibilidades y ambas sumas. La interpretación como conteo de residuos y densidad natural 4679/P para plazo fijo es escrita. No se afirma que P sea el período mínimo. La primera fecha se refiere a j≤24, incluso al tomar índices grandes.

**Borde del reloj.** Para k=135362528 se tiene s=0. El índice está en la clase k=3565160+4251528t con t=31. Con j≤24 la primera fecha es 3 y un visitante es y de índice 66770299 con j=21. Al permitir j=25, el visitante y de índice 105513559 alcanza el propio y en la fecha 0. [OrdenTercero.ejemplo](OrdenTercero.lean) comprueba ambas coincidencias y la primera fecha al plazo original.

## Inducción entre pendientes

Para h=max(20,⌊log₂ k⌋) poner H=⌊6h/5⌋. Como H≥24, las 90 clases admiten siempre una visita a y dentro del plazo por ambos relojes. Se pueden retirar todas de la [obligación derecha](CONSULTA_SALIDA.md#inducción). Para las demás, en s+3 basta exigir F módulo 8 en 5 o 7 y buscar una entrada por el otro predecesor con

    max(25,2s+7,s+20) ≤ j ≤ H.

La equivalencia de [InduccionTercero](InduccionTercero.lean) mantiene las otras fechas, el corte propio y la obligación izquierda. Con H=24 desaparece la consulta a s+3 tras comprobar las clases. Con H>24 las clases previas siguen dando apoyo, aunque puede haber visitas adicionales y adelantarse una primera reunión. Falta probar la reunión eventual en los casos pendientes.

## Conteos a plazo fijo

Se usa H=24 en las dos franjas 2ʰ≤k<2^(h+1) para comparar el mismo suceso. El [árbol numérico](tercer_paso.cpp) recorre los sitios de cada índice. El [segundo control](control_tercero.py) reconstruye las parejas por las progresiones y compara todas las columnas, incluida la primera fecha alcanzada. Verifica también los pasos afines de cada progresión, las contenciones, el orden, los cuatro testigos a 19 y las sumas por período. La exclusión de toda visita anterior en las otras clases usa el árbol simbólico de Lean.

| Altura | Índices con entrada | Primera en s+3 | Con s=0 | Con s=2 |
|---:|---:|---:|---:|---:|
| 20 | 16 | 16 | 13 | 3 |
| 21 | 26 | 26 | 24 | 2 |

Para los mismos 107 524 pendientes de altura 20 con apoyo sólo en x y sin reunión directa, el [cruce por fecha](cruce_tercero_20261216.jsonl) parte de las 1 625 966 consultas restantes después de decidir s+2. La columna formula cuenta los sitios congruentes con 2 módulo 3 en la fecha cero o desde s+3. La columna copa exige además una de las tres ramas en s+3. Se descartan 50 555 consultas y quedan 1 575 411. Entre éstas hay 24 950 en s+3 que se resuelven por las clases. Restan 1 550 461 consultas en otras fechas. El recuento de pendientes se conserva.

## Reproducción

Preparar los objetos y el a20.txt de [la etapa anterior](CONSULTA_SALIDA.md#reproducción). Desde esta carpeta, con D en LEAN_PATH, ejecutar

    python3 -B tabla_tercero.py "$D/TablaTercero.lean" "$D/familias_tercero.csv"
    cmp TablaTercero.lean "$D/TablaTercero.lean"
    cmp familias_tercero.csv "$D/familias_tercero.csv"
    lean --version
    for f in CuatroPares ConstanteDos UmbralTercero FilaTercero TablaTercero FamiliasTercero ClasesTercero AusenciaTercero OrdenTercero InduccionTercero
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    g++ -O3 -std=c++17 -Wall -Wextra -Werror tercer_paso.cpp -o "$D/tercero"
    for h in 20 21
    do
        "$D/tercero" "$h" > "$D/tercero$h.txt" || exit 1
    done
    python3 -B control_tercero.py familias_tercero.csv "$D/tercero20.txt" "$D/tercero21.txt" "$D/a20.txt" "$D/cruce.jsonl"
    cmp "$D/cruce.jsonl" cruce_tercero_20261216.jsonl

La [evidencia](evidencia_tercero.txt) conserva los axiomas de las pruebas, las cuentas, las versiones y las huellas.
