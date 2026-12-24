import CodexBAvocetasBuscarTodasLasPalabrasDeLaFirma

/- Codex B · R1226 · Avocetas. Las rutas desde la diferencia cero enumeran exactamente los índices de una misma firma. Se identifican todas las copias impares y pares. -/
namespace CodexBAvocetasLasCopiasEnElEstadoFinal
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista primera_impar testigo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaVentanaDeLasCopias (valor)
open CodexBAvocetasElNumeroDeCopiasQuePermanecen (copias)
variable {l₁ l₂ l₃ : List ℕ} {c₀ c₁ c₂ c₃ : ℤ}
open CodexBAvocetasLeerLosImparesEnOrdenInverso (pares orden palabra suma reduce longitud ordenada constante formula)
open CodexBAvocetasUnCambioDeEstadoPorImpar (lee cambio balance quita lectura)
open CodexBAvocetasLaDivisibilidadDeLaDiferencia (comparar)
open CodexBAvocetasLasCotasDelComparador (Cabe inicial cabe acotado entre parcial)
open CodexBAvocetasLaFirmaDelSufijo (Paso elige sube)
open CodexBAvocetasTodaPalabraOrdenadaSeRealiza (Realiza existe)
open CodexBAvocetasLaDivisibilidadDeLaDiferencia (retira)
open CodexBAvocetasLaUnicidadDeCadaPalabra (firma original misma unica una prueba)
open CodexBAvocetasElUltimoEstadoRecuerdaLaParidad (fin ultima)
open CodexBAvocetasBuscarTodasLasPalabrasDeLaFirma (Ruta lectura_ruta misma_longitud fin_menor limita)

theorem estados (f : Firma d i w y) :
    Ruta (palabra d i) (d-w) 0 q c₁ ↔
    ∃j, Firma d j w y ∧ fin (d-w) (palabra d j)=q ∧ c₁=(j:ℤ)-i := by
  rw [lectura_ruta]
  constructor
  · rintro ⟨r,l,t,u⟩
    have h := misma_longitud u
    obtain ⟨j,g⟩ := existe l
    obtain ⟨b,e⟩ := (prueba (original f) g h).mp u
    have m := pocos d i
    rw [f.cuenta] at m
    have s := g.2
    rw [←h,longitud,f.cuenta,Nat.sub_add_cancel m] at s
    rw [longitud,f.cuenta,Nat.sub_add_cancel m,f.valor] at b
    exact ⟨j,b,by rwa [s],e⟩
  rintro ⟨j,g,t,e⟩
  have l := ordenada d j
  rw [pares,g.cuenta] at l
  exact ⟨palabra d j,l,t,(comparar f g).mpr ⟨rfl,e⟩⟩

theorem localiza (f : Firma d i w y) :
    (∃q, Ruta (palabra d i) (d-w) 0 q c₁) ↔
      ∃j, Firma d j w y ∧ c₁=(j:ℤ)-i := by
  constructor
  · rintro ⟨q,a⟩
    obtain ⟨j,b,_,e⟩ := (estados f).mp a
    exact ⟨j,b,e⟩
  rintro ⟨j,b,e⟩
  exact ⟨_,(estados f).mpr ⟨j,b,rfl,e⟩⟩

theorem nueva (f : Firma d i w y) (p : 0<w) :
    Nueva d w y ↔ ∀q c, Ruta (palabra d i) (d-w) 0 q c → q=0 := by
  constructor
  · intro n q c r
    obtain ⟨j,g,h,_⟩ := (estados f).mp r
    exact h.symm.trans ((ultima g p _).mpr (primera_impar n p g))
  intro h
  refine ⟨⟨i,f⟩,?_⟩
  rcases Nat.eq_zero_or_pos d with v|v
  · exact Or.inl v
  right
  rintro ⟨j,g⟩
  have b := CodexBAvocetasCincoNivelesDeMargen.eleva g 1
  rw [Nat.sub_add_cancel v,pow_one] at b
  have a := h _ _ ((estados f).mpr ⟨_,b,rfl,rfl⟩)
  have e := (ultima b p _).mp a
  omega

end CodexBAvocetasLasCopiasEnElEstadoFinal
#print axioms CodexBAvocetasLasCopiasEnElEstadoFinal.estados
#print axioms CodexBAvocetasLasCopiasEnElEstadoFinal.localiza
#print axioms CodexBAvocetasLasCopiasEnElEstadoFinal.nueva
