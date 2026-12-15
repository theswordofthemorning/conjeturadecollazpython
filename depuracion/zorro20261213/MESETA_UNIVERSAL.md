# Ratón y Leonas · Cuánto puede cambiar durante una racha impar

15 de diciembre de 2026 · [Diferencias tras la salida](DIFERENCIA_SALIDA.md) · [Árbol finito](ARBOL_FINITO.md) · [Tandas](TANDAS.md) · [Control](evidencia_meseta.txt)

**Contar los pares anteriores da un límite para toda racha impar.** Para cualquier entero positivo n, leer H entradas con el mapa T que divide por dos los pares y lleva un impar a (3n+1)/2. Se sigue aplicando T al llegar a 1. El peso w cuenta las entradas impares anteriores al corte y B=H−w cuenta las pares. A partir del sitio Tᴴ(n) se suponen L entradas consecutivas impares, o equivalentemente 2ᴸ divisor de Tᴴ(n)+1. Se admite L=0.

Para b≥0, sea K(b) el menor entero K≥0 tal que 2^(K+1)·3ᵇ<3^(K+1). Se puede escoger cualquier K mayor. Basta 3b porque (3/2)³>3.

| Regla | Evaluar en H+L equivale a evaluar en | Límite sencillo para la parte añadida |
|---|---|---:|
| F | H+min(L,K(B)) | 3B |
| C₂ | H+min(L,1+K(B+1)) | 3B+4 |

Las dos equivalencias usan el mismo n. No se requiere un padre particular ni una primera racha larga. Al leer el par siguiente se abre un problema distinto.

## Qué visita se admite

En un corte H, para un objetivo y y un exponente p, se admite m si 0<m<n y existe j≥0 tal que

    Tʲ(m)=y,   v=pesoⱼ(m)≤p,   2ʲ·3^(p−v)≤9·2ᴴ.

Esta es la condición Listo. El visitante m+2ʲ·3^(p−v)t llega a y+3ᵖt y permanece por debajo de n+9·2ᴴt para t≥0. En F se usan y=Tᴴ(n) y p=w+2. [La equivalencia con la fórmula directa](MesetaUniversal.lean) incluye la necesidad de la condición. En C₂ se exige y+1=3z y se requieren las visitas a z−1 y 9z−1 con exponentes w+1 y w+3.

## Por qué dejan de entrar visitantes nuevos

La versión general admite un objetivo x que lee L impares y un exponente p≥2 con H+2≤p+B. En H+L el objetivo es y=Tᴸ(x), y+1 es múltiplo de 3ᴸ y el exponente ha pasado a p+L. Si 3ᴸ>2ᴸ·3ᴮ, todo visitante admisible tuvo que dar el mismo último paso impar.

1. Un reloj cero exigiría 3^(p+L)≤9·2^(H+L), incompatible con la desigualdad anterior por H+2≤p+B.
2. Supongamos que llegó por un par desde 2y. Antes del último paso leyó j entradas con v impares y e=j−v pares. El presupuesto 2^(j+1)·3^(p+L−v)≤9·2^(H+L) implica e≤B, sustituyendo la potencia de tres por la de dos. También e≤H porque p≥2.
3. El valor aumentado de ese predecesor dista uno de 2(y+1). La [cota de distancia](RigidezSalida.lean) da 3^min(v,L)≤2^min(v,L)·3ᵉ. Si v≥L ya hay contradicción. Si v<L, multiplicar por 2ᵉ·3^(p+L−v) y aplicar el presupuesto. Se obtiene

       2ᵉ·3^(p+L) ≤ 9·2^(H+L)·3ᵉ ≤ 2^(e+L)·3^(H+2) ≤ 2^(e+L)·3^(p+B).

   La desigualdad central usa e≤H. Vuelve a resultar 3ᴸ≤2ᴸ·3ᴮ.

La [prueba de coste](CosteRacha.lean) excluye las dos posibilidades y [el retroceso](RetrocesoRacha.lean) quita el último paso impar del visitante y del objetivo. Comparten predecesor, el peso y el exponente disminuyen juntos y las dos pendientes se dividen por dos. Se repite hasta el límite indicado. La implicación hacia delante se obtiene siguiendo la trayectoria común.

## Los dos lados

Después del primer impar, si x=Tᴴ(n), las alturas aumentadas de los dos objetivos laterales son (x+1)/2 y 9(x+1)/2. Ambas admiten L−1 impares más. Parten en H+1 con exponentes w+2 y w+4. Basta el presupuesto B+1 en las dos aplicaciones anteriores. Así se obtiene [la equivalencia para C₂](MesetaTerna.lean). Después de por lo menos un impar, el centro vale 2 módulo 3, por lo que C₁ queda fuera.

## Comprobación

[El control](control_meseta.py) compara inversas y trayectorias desde todos los menores en 45 056 inicios y 134 858 cortes, incluidos n=1 y H=0. Se comprobaron además por inversas rachas construidas de 128 impares tras cero a siete pares. Los números concretos del [recuento](evidencia_meseta.txt) no determinan la cota universal.

```sh
python3 -B control_meseta.py --maximo 8192 --corte 10 --racha 128
```

Lean 4.32.2 verificó los cuatro módulos con `#print axioms`. Sólo aparecen propext, Classical.choice y Quot.sound. Para decidir si hay una profundidad común entre todos los miembros de una progresión hace falta además [recuperar el origen de cada visita](ARBOL_FINITO.md).
