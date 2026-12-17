# Ratón, Leonas, Cigarras y Vicuñas · Una lista para todo el prefijo

17 de diciembre de 2026 · C152, B143 y A142 · [Flechas](GRAFO_TERMINALES.md) · [Coste entre componentes](ORIENTACION_ALTURA.md) · [Evidencia](evidencia_orientacion.txt)

## Regla exacta

En enteros positivos, T(a) divide al par por dos y lleva al impar a (3a+1)/2, incluso después de 1. Para H natural, sean S(H,x) todas las hojas de las [bajadas estrictas](HUELLAS_PREFIJO.md#cadenas-decrecientes) desde las fechas 0…H de x. Se permiten cero bajadas. Interesan además todos los n≥0 tales que alguna de esas bajadas, incluida la vacía, pasa por cₙ=24n+17.

Si a+1=2ʳv con v impar, escribir F(a)=3ʳv. Elegir dos rutas de bajada hasta un terminal. Cada una aplica la primera regla permitida de su orden y se detiene si no hay regla.

| Regla | Condición para a>1 | Imagen | Coste |
|---|---|---|---|
| P | a par | a/2 | 1 |
| D | a≡1 módulo 4 | (3a+1)/4 | 1 |
| R | a≡2 módulo 3 | (2a−1)/3 | 0 |
| V | a impar y F(a)≡1 módulo 4 | ⌊a/2⌋ | 1 |

- El orden R, D, P, V da la hoja inicial e(a) y el coste A(a).
- El orden D, P, V, R da la hoja final z(a) y el coste B(a).

Ambas hojas de 1 son 1 con coste cero. Sean y=Tᴴ(x) y E el número de valores pares entre Tⁱ(x) para 0≤i<H, contando el 2. La hora límite es J=E+B(y). El presupuesto **J−A(x) es siempre no negativo**.

1. Empezar en el terminal s=e(x) a la hora i=A(x). Anotar s.
2. Si i=J, terminar. Si s=1, esperar hasta J en 1 y terminar.
3. Para s>1, F(s)=36n+27 determina n. Anotarlo, tomar d=18n+13=⌊F(s)/2⌋, sumar 1+A(d) a i y reemplazar s por e(d). Anotar el nuevo s y volver al paso 2.

**La última hoja es z(y). Las hojas anotadas dan exactamente S(H,x) y los índices anotados dan exactamente las bifurcaciones cₙ usadas.** Se toman conjuntos al comparar, sin deducir multiplicidades de rutas. Se llega a J sin sobrepasarlo. Hay a lo sumo J−A(x) flechas reales. No se requiere aciclicidad. Si se repite una hoja antes de J hay que conservar el reloj.

## Ejemplo

Para x=3201023 y H=20 la lista es

    1067007 → 34610095 → 3650283 → 1539963.

Los n son 2563710, 4867044 y 228142. Este prefijo da el [puente entre 316151 y 281023](ORIENTACION_ALTURA.md#un-cambio-de-selector). Para x=17 y H=0 hay una flecha de 7 a 1 y dos unidades de espera. Para x=2 y H=0 se empieza y termina en 1. La unidad de espera distingue P de R aunque ambas bajadas lleguen a 1.

## Prueba

Las [fuentes](FuenteTerminal.lean) dan una única hoja sₙ de bₙ=16n+11, con F(sₙ)=36n+27. Cada terminal mayor que 1 corresponde a un solo n. La flecha en cₙ va de sₙ a e(dₙ), con dₙ=18n+13. La prioridad R es esencial para la forma de lista que se prueba aquí.

Primero, [PrioridadR](PrioridadR.lean) y [UltimaHoja](UltimaHoja.lean) propagan cualquier propiedad estable al seguir las flechas de un mismo valor. Desde e(a) se alcanza cualquier hoja y desde ella se alcanza z(a). Al avanzar T en un impar se conserva e porque R vuelve al impar. En un par se conserva z porque la última ruta usa P. [ExtremosPrefijo](ExtremosPrefijo.lean) da así las dos rutas para cada hoja del prefijo. Los dos extremos sin horas podrían ser insuficientes si se cerrara un ciclo.

Para fijar las horas, poner I(a,i)=(e(a),i+A(a)) y Z(a,i)=(z(a),i+B(a)). Una flecha de sₙ a hora i conduce a I(dₙ,i+1). Se admite además esperar una unidad en 1. Consideremos sólo flechas justificadas por los valores que se estén usando.

Para cada bajada a→b de coste j se prueban los dos recorridos

    I(a,i) →* I(b,i+j),       Z(b,i+j) →* Z(a,i).

También se prueba I(a,i) →* Z(a,i). La inducción es en a. En un terminal los dos puntos coinciden. En los demás valores basta encerrar una bajada para obtener el recorrido completo por su hijo. La bajada preferida en cada extremo da igualdad en ese extremo. Las demás se verifican en los cruces siguientes.

| Cruce | Cómo se comparan las horas |
|---|---|
| P y R | Desde el hijo de R se aplica D hasta el de P. En a=2 se usa una espera en 1. |
| D y V | En a=8j+5 se tiene D,P,R hasta 2j+1 y V,P hasta ese mismo valor. Ambos costes son dos. Si se admite R en a, se usa además el cruce R,V. |
| R y V | Las dos órdenes R,V y V,R alcanzan el mismo valor y cuestan uno. |
| R y D en 24j+5 | R,V,D y D,P,R llegan a 6j+1 con coste dos. Para j=0 se sustituye la D desde 1 por una espera. |
| R y D en 24j+17 | El hijo de R sólo baja por R hasta sⱼ, con coste cero. La propia flecha a I(dⱼ,i+1) da el enlace y se usa la inducción dentro de dⱼ. |

[PesoFlechas](PesoFlechas.lean) fija los costes. [PesoCruces](PesoCruces.lean) y [PesoRamas](PesoRamas.lean) verifican ambos extremos, incluidas las condiciones de prioridad y la composición a lo largo de cualquier ruta.

En un paso par se usa el encierro de P con coste uno. En un paso impar se invierte el encierro de R con coste cero. Por tanto las I avanzan de fecha en fecha y las Z también. Para toda hoja de una fecha intermedia hay una ruta desde I(x,0) hasta Z(y,E) que pasa por ella. Para cada cₙ usado hay una que pasa por sₙ **antes** de J, pues queda al menos la unidad de D. [PesoPrefijo](PesoPrefijo.lean) prueba el encierro temporal y la no negatividad.

Finalmente, todas las flechas, aun si se permiten todos los n, tienen sucesor único y aumentan la hora estrictamente. Dos recorridos desde el mismo punto coinciden hasta el fin del más corto. Así, al quitar la condición de uso, todo punto de hora ≤J que se alcance pertenece al recorrido justificado. Cada fuente visitada a hora <J debe tener su flecha justificada. En 1 sólo cabe esperar. [ListaTerminales.hojas y fuentes](ListaTerminales.lean) certifican las dos equivalencias, con desigualdades distintas en el borde.

## Control y alcance

[El programa](reloj_terminales.py) compara la lista contra la enumeración ramificada de hojas y valores cₙ. Con x de 1 a 65536 y H en {0,1,2,8,20,35} se verificaron 393216 pares. Para esos plazos las longitudes máximas de lista sin repetir las esperas fueron 5, 6, 6, 7, 9 y 11. Hay controles adicionales en 1, 2, 5, 17, el puente del ejemplo y x=2¹²⁰−1 con H=120. La [evidencia](evidencia_orientacion.txt) conserva los resultados. Desde esta carpeta ejecutar

    python3 -B reloj_terminales.py --hasta 65536 --plazos 0 1 2 8 20 35

Como contraste del [censo de dos alturas](CONTROL_CAMBIO_ALTURA.md#reproducción), el [segundo control](control_lista_terminales.py) reconstruye los grupos sólo con las listas. Compara el mínimo de cada terminal antiguo, todos los lados de las componentes pendientes y sus mínimos en la ampliación. Usa los archivos auxiliares de aquel censo.

    python3 -B control_lista_terminales.py "$d" --desde 13 --hasta 18

El cálculo usa enteros de Python. Lean verifica enunciados sobre naturales, sin certificar el programa. El límite J usa la fecha H concreta. La prueba no proporciona un H que fuerce descenso para todo origen.
