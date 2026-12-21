# Fase 4 · Modo Berserker

**Niveles de abstracción y observación matemática variables.**
Método de Omar Said. [Estado](depuracion/fase4_20261218/ESTADO.md) ·
[Primeras 20 tandas](depuracion/fase4_20261218/PRUEBA.md) ·
[Planilla](depuracion/fase4_20261218/tandas.json) ·
[Piloto en seis niveles](depuracion/fase4_20261218/PILOTO.md)

[Complex · Tandas](depuracion/mapa20261011/MapaDependenciasComplex.html#fase4) ·
[119 fichas](depuracion/mapa20261011/MapaDependenciasComplex.html#metodos) ·
[Balance de las primeras 20](depuracion/fase4_20261218/BALANCE.md) ·
[Regresos bajo un techo](depuracion/fase4_20261218/REGRESOS.md)

La pregunta sigue siendo cómo dar a **cada** \(n>1\) un positivo
menor que comparta su órbita. Los relojes de llegada pueden diferir.
En \(n=212383+589824t\) hay que cubrir todo \(t\ge0\).
Cambiar de nivel cambia qué objeto se sigue y qué información se
conserva. Al volver a la casa se exige el enlace para el mismo origen.

## NivelesDeAbstraccion()

Elegir una sola fila principal. Abrir únicamente las fichas que
necesite la pregunta de esa tanda.

| Nivel | Objeto | Pregunta y métodos de las fases anteriores |
| --- | --- | --- |
| [0 · Cajón](depuracion/fase4_20261218/METODOS.md#0-cajón) | Una pareja | ¿Dónde se juntan? Seguir las paridades, la altura, los dos relojes y la continuación de la uve. |
| [1 · Casa](depuracion/fase4_20261218/METODOS.md#1-casa) | Un padre | ¿Qué vale para todo parámetro? Fórmula afín, socio menor, descenso y primera visita. |
| [2 · Barrio](depuracion/fase4_20261218/METODOS.md#2-barrio) | Padres con una propiedad común | ¿Qué se puede trasladar? Intersecciones, prefijos, visitantes y ganancia neta. |
| [3 · Ciudad](depuracion/fase4_20261218/METODOS.md#3-ciudad) | Los 6800 y sus cargas | ¿Dónde está el mínimo? Criba, parejas y ternas, cuentas de Banthia y desacuerdos permanentes. |
| [4 · Planeta](depuracion/fase4_20261218/METODOS.md#4-planeta) | Enteros con signo y extensiones 2-ádicas | ¿Qué dato se pierde al leer un prefijo? Fantasmas, precios de imitación y Camaleonas. |
| [5 · Especie](depuracion/fase4_20261218/METODOS.md#5-especie) | Mapas hermanos | ¿Qué hipótesis distingue a \(3n+1\)? Probar la idea contra ciclos reales de \(3n-1\) y \(5n+1\). |

## CajaDeCambiosAutomatica()

**1ª** Lean · **2ª** dos recuentos exactos independientes ·
**3ª** ensayo amplio · **4ª** exploración breve ·
**5ª** lectura y analogía.

* Subir un nivel tras tres muros consecutivos o al reaparecer un
  obstáculo bajo otra forma. Bajar cuando se sabe que existen casos
  pero falta identificarlos. Si coinciden ambas señales se busca primero
  el testigo. En un extremo se conserva la fila y se examina el paso
  concreto o la propiedad común de los mapas.
* Una sorpresa exige tercera en la próxima tanda. Para primera citar
  un ensayo favorable de cuarta o tercera que pruebe la pertinencia
  de esa vía. Tras certificar, salir de primera. Vigilar memoria y
  coste. Separar el tiempo local del saldo comercial.
* Anotar número, nivel, marcha, resultado, límite y una línea desde
  cada nivel vecino. Mantener las [tres preguntas de fase 3](FASE_3_EL_ZORRO_DE_3_COLLATZ.md#tres-preguntas-para-cada-tanda)
  sobre origen, suficiencia y familias añadidas. Un ejemplo cambia una
  conjetura. Retirar un padre exige una prueba universal.

Desde la raíz, [la caja](depuracion/fase4_20261218/caja.py) comprueba
la planilla y recomienda nivel y marcha para una pregunta propuesta.

```bash
python3 -B depuracion/fase4_20261218/caja.py --objeto padre --marcha 4
```

La [premisa de Omar](PREMISA_DE_INVESTIGACION.md), la [copa y sus uves](FASE_2_RATON_CON_COLLATZ.md#la-copa-y-las-uves)
y la [comparación entre padres](depuracion/zorro20261213/TANDAS.md#comparar-padres)
siguen vigentes. Los textos originales conservan las hipótesis y pruebas.
