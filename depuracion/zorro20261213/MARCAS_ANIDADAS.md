# Ratón, Leonas, Cigarras y Vicuñas · Cuántas hojas puede exigir una sola fecha

16 de diciembre de 2026 · C135, B126 y A125 · [MarcasAnidadas](MarcasAnidadas.lean) · [DescensoAnidado](DescensoAnidado.lean) · [Evidencia](evidencia_ventana_exacta.txt)

Usar T positivo y las marcas cₙ=24n+17. Para todo j≥0 existe un lado izquierdo elegido x=9l+2≤216·32ʲ con al menos j+1 terminales distintos ya en S(x). Se puede pedir que [λ(x)](PLAZO_HOJAS.md) sea al menos 5j+2.

## Construcción

Si 9n=32m+16 entonces dos dobles y una mitad llevan de cₙ a cₘ. Consumen cinco pasos ordinarios y se tiene λ(cₙ)=5+λ(cₘ). En cada marca también cabe R hacia 16n+11, con hoja sₙ. En fecha tres desde la marca se visita Zₙ. Por tanto una cadena de j enlaces da visitas a fuentes estrictamente decrecientes en fechas 5i+3, i=0,…,j. La unicidad de fuente implica que todas esas hojas son distintas.

Elegir 0≤u<207 con 32ʲu≡62 módulo 207. Se parte de 62 y se multiplica por 110 módulo 207 por cada enlace requerido, pues 32·110≡1. Definir 23n+16=32ʲu. Se obtiene n≡2 módulo 9 y l=(8n+5)/3 entero, l≡7 módulo 8 y l≢2 módulo 9. En el siguiente enlace 23m+16=32^(j−1)·9u, de modo que la construcción continúa. La cota sobre u da la de x.

Con la [cota superior](LONGITUD_VENTANA.md), el máximo de hojas sobre elegidos x≤X en fecha cero es de orden log X. El argumento inferior se aplica tomando el mayor j con 216·32ʲ≤X. Esto incide en el coste de listar todas las etiquetas. No es una cota inferior para decidir si dos conjuntos se cortan.

## Descenso certificado

En Red(L,H), un lado de código v con v/2<L (división entera) desciende a un elegido menor si alguna hoja s de su huella cumple 2s<3v. En efecto, el [índice distinguido](IndiceTerminal.lean) k satisface 3k≤s y su código es a lo sumo 2k. Ese elegido contiene la hoja en fecha cero. Para una [visita](PREFIJO_EXACTO.md) a Zₙ basta 2(16n+11)<3v porque sₙ≤16n+11.

En la cadena con j≥1 se aplica la desigualdad a la segunda marca y v=2l. Hay descenso desde H=0 siempre que l<L. La construcción deja abierta la magnitud del máximo restringido a mínimos que persisten.
