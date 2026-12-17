# Ratón, Leonas, Cigarras y Vicuñas · Cuándo aparece una componente de exceso

17 de diciembre de 2026 · C169, B160 y A159 · [Ciclos](CICLO_TECHO.md) · [Evidencia](evidencia_cierre_techo.txt)

En los positivos usar T(a)=a/2 para a par y (3a+1)/2 para a impar, prolongado tras el 1. Red M une los enteros de 1 a M por todas las bajadas P, D, R, V e inversas. El exceso E(M) cuenta las componentes sin el 1 ni fuente cerrada. Para n≥0 emplear la fuente sₙ, única hoja de 16n+11, y escribir

    cₙ = 24n+17,      dₙ = 18n+13,      zₙ = 27n+20 = T(dₙ).

**E(M+1)−E(M) vale 1 exactamente si M=24n+16 y Red M conecta sₙ con dₙ. En todos los demás casos vale 0.** Llamar cierre al cumplimiento de esa conexión en cₙ−1. Cada cierre obliga a que zₙ esté en un ciclo ajeno al 1.

## Por qué sólo cuenta esa conexión

Las componentes de exceso [persisten separadas](CICLO_TECHO.md). Llamar nueva a una componente de exceso que no contenga ninguna de ellas. Su mínimo m es terminal y tiene fuente activa bajo M+1. Como sⱼ≤16j+11<cⱼ, resulta m≤M.

Toda componente antigua que entre en la nueva debe tener una fuente cerrada, pues quedan excluidos el 1 y el exceso anterior. Esa fuente deja de ser cerrada justo al subir el techo. Por tanto cₙ=M+1 y sólo puede tratarse de sₙ. En el techo nuevo, cₙ conecta sₙ con dₙ por las ramas R y D. Ambos extremos ya estaban bajo M, así que sus componentes anteriores tenían la misma fuente cerrada. Esto prueba la necesidad y la unicidad.

Para la vuelta, supongamos Red M sₙ dₙ y cₙ=M+1. [ProyeccionTecho](ProyeccionTecho.lean) prueba que toda conexión bajo M+1 entre dos vértices antiguos ya existía bajo M. Se proyecta cada arista a sus hojas iniciales e. El reloj da un avance de la lista entre ellas. Una flecha de la lista usa un puente bajo M o es la flecha nueva, que se reemplaza por la conexión supuesta. Las hojas de los extremos de una bajada quedan bajo M por descenso estricto.

Así, al abrirse la fuente sₙ, su antigua componente queda sin fuente cerrada, sigue separada del 1 y de los excesos antiguos y conserva su mínimo. El vértice añadido tiene bajadas y no puede ser fuente. [NacimientoTecho](NacimientoTecho.lean) certifica la equivalencia y la unicidad. La diferencia de recuentos se deduce por persistencia.

## Repetición del valor marcado

La marca de sₙ en dₙ da una visita a zₙ desde Q(dₙ), después de consumir la primera entrada par y un paso más. En particular hay una visita posterior a la de fecha 1 desde dₙ. De ahí un retorno de zₙ de duración positiva. Se excluye el 1 por la permanencia del mínimo de exceso. Por inducción en el techo, cada componente de exceso contiene algún dₙ con cierre y cₙ bajo el techo. [CierreTecho](CierreTecho.lean) prueba que existe cierre si y sólo si existe un ciclo ajeno al 1. La [identificación del máximo](MAXIMO_CICLO.md) individualiza cada ciclo.

## Contraste finito

    python3 -B control_cierre_techo.py --hasta 200000

El [control](control_cierre_techo.py) compara la conexión de sₙ y dₙ justo antes de añadir cₙ con la lista desde e(dₙ). Para la lista se memoiza la salida de cada índice anterior hacia el primer índice mayor o hacia 1. El cálculo se detendría en el primer cierre.

Entre 0 y 200000 inclusive se obtuvieron 114742 llegadas a la componente de 1 y 85259 a otra fuente cerrada de índice mayor, sin cierres. La [evidencia](evidencia_cierre_techo.txt) registra las consultas a salidas ya resumidas, no la longitud ordinaria de las órbitas.

Cada activación sin cierre corresponde al [precio de un único mínimo antiguo](PRECIO_MINIMO.md).
