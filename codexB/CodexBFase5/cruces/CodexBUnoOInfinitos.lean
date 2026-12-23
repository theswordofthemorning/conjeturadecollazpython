import CodexBTriangulaDosMapas

/- Codex B · Ley exacta del mapa de 45: una realización o copias
   arbitrariamente altas en toda clase. El primer fallo del orden
   ya da el radio mínimo de reconstrucción. -/
namespace CodexBUnoOInfinitos
open CodexBEncuentroDieciseis (viajero)
open CodexBBolaDeLaCarta (Bola Vista)
open CodexBRedEnUno (Igual Reconoce)
open CodexBOrdenDeLaBola (Hilo Lectura Compatible cabe corta)
open CodexBTriangulaDosMapas (lectura identifica)
open CodexBLeeElCentro (minimo realiza menor)
open CodexBDicotomiaDeLaBola (necesario copia)
open CodexBComparacionDeRutas (Inversion)
open IgualdadIdentitaria
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x X a y R S : ℕ} {u : ℤ × ℤ}
set_option maxHeartbeats 1100000

theorem fija (p : ¬Compatible R x) : Reconoce R x := by
  rintro X _ ⟨F,g⟩
  by_contra neq
  apply p
  intro a b u v c d r
  by_contra! h
  obtain ⟨A,t⟩ := (g.izquierda a).mp (cabe c)
  obtain ⟨B,q⟩ := (g.izquierda b).mp (cabe d)
  exact neq (identifica (lectura g t c) (lectura g q d) r ((g.orden t q).mp r) h).2.2.symm

theorem exacta (h : viajero x) : Reconoce R x ↔ ¬Compatible R x :=
  ⟨necesario h,fija⟩

theorem una_copia (h : viajero x) (g : Igual R x X) (e : x≠X) :
    ∀ z, 0<z → ∀ B, ∃ y, B<y ∧ viajero y ∧ Igual R x y ∧ Identicos y z :=
  (CodexBDicotomiaDeLaBola.todas h).mp
    (of_not_not fun p=>e (fija p X (CodexBRedEnUno.viajeros g h) g).symm)

theorem no_hay_intermedio (h : viajero x) (R : ℕ) :
    Reconoce R x ∨ ∀ z, 0<z → ∀ B,
      ∃ y, B<y ∧ viajero y ∧ Igual R x y ∧ Identicos y z :=
  (em (Compatible R x)).elim (fun p=>.inr ((CodexBDicotomiaDeLaBola.todas h).mp p))
    (fun p=>.inl (fija p))

theorem amplia (p : R≤S) (h : Lectura R x a u) : Lectura S x a u := by
  rcases h with ⟨n,l,r⟩|⟨⟨k,t,w,e⟩,z,v,b,g,⟨n,l,r⟩,q⟩
  · exact .inl ⟨n,l.trans p,r⟩
  exact .inr ⟨⟨k,t.trans p,w,e⟩,z,v,b,g,⟨n,l.trans p,r⟩,q⟩

theorem reduce (p : R≤S) (t : Compatible S x) : Compatible R x :=
  fun _ _ _ _ g h r=>t (amplia p g) (amplia p h) r

theorem antes (h : viajero x) : R<minimo x ↔ Compatible R x := by
  constructor
  · exact fun l=>of_not_not fun p=>l.not_ge (menor h (fija p))
  exact fun p=>lt_of_not_ge fun l=>necesario h (realiza h) (reduce l p)

theorem despues (h : viajero x) : minimo x≤R ↔ Reconoce R x := by
  rw [exacta h,←antes h,not_lt]

theorem inversion (h : viajero x) (g : Inversion R x) : minimo x≤R :=
  (despues h).mpr (fija (corta g))

theorem distingue (h : viajero x) (a : ¬Identicos x 1) :
    (¬∃ y, viajero y ∧ Igual R x y ∧ Identicos y 1) ↔ minimo x≤R := by
  constructor
  · intro t
    by_contra! l
    obtain ⟨y,_,_,p,q,r⟩ := copia h ((antes h).mp l) (by decide : 0<1) 0
    exact t ⟨y,p,q,r⟩
  rintro l ⟨y,p,q,r⟩
  exact a (((despues h).mp l y p q) ▸ r)

end CodexBUnoOInfinitos
#print axioms CodexBUnoOInfinitos.fija
#print axioms CodexBUnoOInfinitos.exacta
#print axioms CodexBUnoOInfinitos.una_copia
#print axioms CodexBUnoOInfinitos.no_hay_intermedio
#print axioms CodexBUnoOInfinitos.antes
#print axioms CodexBUnoOInfinitos.despues
#print axioms CodexBUnoOInfinitos.inversion
#print axioms CodexBUnoOInfinitos.distingue
