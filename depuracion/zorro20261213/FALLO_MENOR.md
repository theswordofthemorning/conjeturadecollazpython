# Ratón y Leonas · Un fallo menor en la misma progresión

16 de diciembre de 2026 · [Consultas en la clase 11](CONSULTAS_NUEVE.md) · [Clase estable](TRES_DESDE_ONCE.md) · [Prueba en Lean](FalloMenor.lean) · [Evidencia](evidencia_fallo_menor.txt)

En los positivos usar T(n)=n/2 para pares y (3n+1)/2 para impares, continuando tras 1. Escribir x=9k+2, k≥0, R(x)=9x+2. Bien(k) significa que x y R(x) tienen algún valor común, admitiendo dos relojes independientes. Bajo(x,z) significa que para algún i≥0 se tiene 12·(Tⁱ(z)+1)≤x.

**Si Bajo(x,x) y Bajo(x,R(x)) y falla Bien(k), entonces falla Bien(l) para algún 0≤l<k.** El fallo se refiere a la separación permanente. La implicación no vale por el mero hecho de que se haya agotado un presupuesto de pasos.

En particular Collatz equivale a

    para todo k≥0, Bien(k) o bien [Bajo(x,x) y Bajo(x,R(x))].

Se pueden elegir independientemente las fechas de los dos descensos y de los encuentros. La base k=0 necesita Bien(0), que se ve en 2 y 20, pues T⁵(20)=2. Esta alternativa de descenso admite más testigos que buscar el encuentro directo dentro del mismo plazo.

## De dónde sale el doce

Para a positivo, g(a) es la clase de reunión de 2a−1. La [tabla de caminos](fallo_menor_20261216.txt) permite reducir todo a>1 a un índice positivo menor bajo la sola hipótesis de Bien(l) en los 9l+2<24a. Se cubren las 36 progresiones iniciales con 87 hojas, módulo máximo 2304. Hay 389 aristas y 41 consultas.

Las aristas incondicionales son las de [Ratón](../raton20261212/Banda.lean). Cada consulta adicional usa g(p)=g(2p) con p≡3 módulo 12 y p<32a. Si p=12l+3, la [conversión exacta](TresDesdeOnce.lean) equivale a Bien(l) con 9l+2=(3p−1)/4<24a. La pendiente de la consulta respecto al parámetro común v puede alcanzar 32 veces la inicial. El término independiente queda estrictamente por debajo de esa razón. Los índices intermedios de las aristas incondicionales pueden ser mayores.

Si se dispone de Bien(l) para 9l+2<X, la inducción fuerte en a alcanza todos los 24a≤X. Al pasar a n=2a−1 aparece 12(n+1)≤X. Para n par basta dividir por dos, conservando la desigualdad. En consecuencia todos los n positivos en ese rango llegan a 1. Aplicar esto a los dos representantes de x y R(x) con X=x demuestra Bien(k) suponiendo todas las consultas menores. La contraposición da el fallo menor. La inducción fuerte en k, seguida de la anterior para cada corte X, prueba la equivalencia universal.

## Qué parte de la copa gana

La [barrera de un cuarto](CONTINUACION_REAL.md#4-los-mismos-orígenes-admiten-descenso) tiene en la clase 2 al menos c·2^(0,918h) ejemplos en cada franja alta que ya satisfacen ambos descensos a tiempo h. En efecto 12·(2^(0,99h)+1)≤9·2ʰ para h suficientemente grande. Ninguno puede ser el primer fallo permanente de Bien, aunque no se encuentre con ningún Rᵈ en 5h/4 pasos. Esta exclusión usa la inducción y no consume una reunión futura como dato.

Para combinar el descenso con un plazo finito H se puede pedir Bien con ambos relojes ≤H, o los dos descensos con fechas ≤H. Cada caso que cumple el filtro tiene resuelto el paso de inducción. [El recuento simultáneo](PREFIJO_IMPAR.md) determina cuánto queda a H=h. El exponente suficiente de 0,91 para la cuenta global de separaciones no se transfiere automáticamente a una cuenta de posibles **primeros** fallos. Basta un solo primer fallo real para impedir la inducción. Sigue pendiente excluirlos todos.

## Reproducción

[El generador](fallo_menor.py) admite reconstruir los caminos con búsqueda en anchura. El núcleo de Lean evalúa las identidades afines de cada arista, la partición, las dos inducciones y la implicación, usando las tablas completas. Se puede preparar un directorio temporal siguiendo las dependencias de [Banda](../raton20261212/comprobar_banda.sh). Desde esta carpeta ejecutar

    export LEAN_PATH="$(mktemp -d)"
    (
        set -e
        cd ../raton20261212
        python3 -B banda_doce.py 768 --lean "$LEAN_PATH/BandaDoce.lean" --impares "$LEAN_PATH/BandaSeis.lean" > "$LEAN_PATH/doce.txt"
        cmp "$LEAN_PATH/doce.txt" evidencia_banda_doce.txt
        for f in Salidas PuenteFases Copa TresUnos LimitesTres ReduccionTres MapaFamilias UnPasoMas InicioTernario DiferenciaTrece DesfaseTrece SaltoTrece BloquesTrece SieteRelojes Banda; do lean -o "$LEAN_PATH/$f.olean" "$f.lean"; done
        (cd "$LEAN_PATH" && lean -o BandaDoce.olean BandaDoce.lean && lean -o BandaSeis.olean BandaSeis.lean)
        for f in BandaIntervalo BandaSiete BandaEscalas DescensoRamas; do lean -o "$LEAN_PATH/$f.olean" "$f.lean"; done
    )
    for f in UnaClase IndiceOnce BandaOnce; do lean -o "$LEAN_PATH/$f.olean" "$f.lean" || exit 1; done
    python3 -B banda_once.py --ruta . --destino "$LEAN_PATH/TablaOnce.lean"
    (cd "$LEAN_PATH" && lean -o TablaOnce.olean TablaOnce.lean)
    lean -o "$LEAN_PATH/TresDesdeOnce.olean" TresDesdeOnce.lean
    lean --version
    lean -o "$LEAN_PATH/FalloMenor.olean" FalloMenor.lean
    python3 -B fallo_menor.py --archivo fallo_menor_20261216.txt --destino "$LEAN_PATH/TablaMenor.lean" --buscar
    (cd "$LEAN_PATH" && lean -o TablaMenor.olean TablaMenor.lean)
    sha256sum fallo_menor_20261216.txt
