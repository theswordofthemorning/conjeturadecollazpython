# Ratón y Vicuñas · Redes dentro de un solo padre

## C277. Criterio fijado

Se mantiene el objetivo de [igualdad con la base](IDENTIDAD_BASE.md).
En n(t)=212383+589824t con t≥0, X(t)=T¹⁶(n(t))=574085+1594323t.
T divide por dos en el par y usa (3z+1)/2 en el impar positivo, sin
parar en 1. Se permite cambiar de parámetro tantas veces como se
necesite. En cada enlace se exige un valor común entre las dos listas
que empiezan en X y terminan tras L aplicaciones de T. Buscar un L
fijo para el que esto recupere exactamente todas las igualdades
identitarias y estudiar la componente de t=0. El plazo es por enlace.

## B268. Cuánto hay que recorrer por enlace

**El mínimo L para recuperar todas las igualdades es 59.** La longitud
de las cadenas queda libre. El resultado conserva las componentes que ya
tuviera el mapa. Sigue abierto demostrar que hay una sola.

Sea D(y) el menor j con Tʲ(X(t))=y para algún t. Si D(y)≤H para toda
unidad positiva módulo 3, L=H+1 basta. En efecto, sustituir cada sitio y
de una órbita por un t que lo visita en hasta H pasos. El sitio siguiente
de T se alcanza desde el mismo t a más tardar en H+1. Hay así una arista
al representante siguiente. Para un paso impar clásico ambas rutas se
juntan en la mitad del valor clásico, también dentro del presupuesto.
Desde X(t) sólo se visitan unidades. Un encuentro de dos órbitas da dos
cadenas que se unen al llegar al punto común. A la inversa, toda arista
preserva la identidad y también lo hace una cadena finita por transitividad.

[RedBase.lean](RedBase.lean) prueba esta implicación, la equivalencia
con la conexión a cero bajo cobertura y la versión incondicional con
L=1062882 por [potencias](IdentidadBase.lean). Para L=59 se usa además
el cálculo entero siguiente.

## A267. Comprobar H=58 y excluir L=58

Poner p=3¹³ y x=574085. Con a lo sumo k entradas impares en la
inversión desde y, basta conocer y módulo m=p·3ᵏ. Un paso inverso par
da 2y. Uno impar da (2y−1)/3 y requiere y≡2,8 módulo 9, porque ninguna
ruta desde X(t) visita un múltiplo de tres. Sólo se consume una cifra
ternaria en el segundo caso. En ambos el entero real sigue siendo
positivo. Un valor positivo congruente con x módulo p es algún X(t).

Por ello la distancia con ese presupuesto es cero en x módulo p y
en los demás restos es uno más el mínimo de la distancia de 2y con el
mismo k y, cuando procede, la distancia de (2y−1)/3 con k−1. Para
k=0 sólo hay duplicaciones. El [cálculo](red_base.cpp) recorre el
ciclo en sentido inverso desde cada x+bp hasta el siguiente de estos
restos. Cada tramo mide 2·3¹² porque 2 tiene ese orden módulo p.
En efecto, en cada tramo las proyecciones recorren todas las unidades
una vez y cada división modular por dos permuta las fibras. El control
por orden natural verifica aparte la ecuación en cada unidad. Truncar
las distancias en 255 conserva todas las respuestas hasta 58.

Desde k=8 basta volver a abrir las tres extensiones de cada resto
pendiente. Para probar cada una se consideran los j−1 pasos pares
previos al primer impar y se reinicia en (2ʲy−1)/3 con plazo reducido
en j y una cifra menos. Si se hubiera consumido la precisión completa,
responde la tabla. La rama sin impar también figura en ella. De
250723397 pendientes para k=8 se pasa a dos para k=15 y cero para k=16.
Se cubren así las 45753584909922 unidades módulo 3²⁹ sin recorrerlas
por separado. Esto garantiza una entrada desde el padre para cualquier y.
El parámetro de entrada depende de y y puede ser muy grande.

El extremo inferior usa y=756994904050345. El [control en Python](control_red_base.py)
invierte físicamente hasta 58 sin limitar impares. No hay visita entre
los 26476341 nodos hasta 57. En 58 hay dos parámetros, entre ellos
a=85838097159831338724. Un segundo cálculo cruza los prefijos binarios
en el paso 18 con la inversión final y obtiene los mismos dos.

Con L=58 la propiedad de visitar alguna vez y se conserva por cada
arista. En efecto si X(t) lo alcanza en k pasos, k≥58, y un encuentro
a fecha i≤58 permite al otro miembro seguir k−i pasos adicionales.
X(0) nunca lo visita. Por tanto no existe cadena de plazo 58 desde
a hasta 0. Con 59 la [cadena de 19 aristas](enlaces_red_base_20261217.txt)
se comprueba completa en Lean. Cada línea da t, i, u, j y el valor
Tⁱ(X(t))=Tʲ(X(u)). La cadena demuestra que a pertenece a la identidad
de la base. El argumento inferior en Lean toma como hipótesis la ausencia
de entradas hasta 57. La enumeración de esas entradas y la cobertura
general del plazo 58 son externas al núcleo.

[Datos](evidencia_red_base.txt) y [axiomas](evidencia_lean_red_base.txt).
La versión con corte 8 necesita algo más de 9,3 GB de RAM. Tras preparar
los módulos de [IdentidadBase](IdentidadBase.lean), usar Lean 4.32.2.
El recuento de C++ se ejecuta una sola vez por configuración.

```sh
g++ -O3 -std=c++17 -fopenmp red_base.cpp -o /tmp/red_base
/tmp/red_base 58 8 16 4
python3 -B control_red_base.py --particion 18 --salida /tmp/enlaces_base.txt
cmp /tmp/enlaces_base.txt enlaces_red_base_20261217.txt
lean RedBase.lean
```

El plazo fija una formulación finita por paso. Para resolver el padre
haría falta probar que cada t tiene una cadena a cero. Se retiran cero
padres del recuento de [Quince menos](QUINCE_MENOS.md).
