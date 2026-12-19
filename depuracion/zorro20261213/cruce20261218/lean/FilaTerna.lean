import BandaCorta

/-!
  En la serie de Victus 2 se puede exigir una clasificación exacta de
  todos los miembros de una lista finita en el plazo corto. Cada reunión
  detectada así se certifica para un cilindro entero.
-/
namespace TresPistas
open Fuse Fuse.Linear Finset Auditoria Fibras Salidas CollatzLocal
open scoped Classical
variable {k m x q : ℕ} {u v : Pt} {s : Finset Pt} {P : ℕ → Prop}

theorem exacta :
    juntas k x u v ↔ iterar k (lift u x) = iterar k (lift v x) ∧
      u.1 + Reinicios.peso k (lift u x) = v.1 + Reinicios.peso k (lift v x) := by
  refine ⟨fun e => palabra e rfl,fun ⟨e,h⟩ => ?_⟩
  rw [(fisica k x u).1,(fisica k x v).1,lift,lift] at e
  rw [(fisica k x u).2,(fisica k x v).2] at h
  rw [h] at e
  exact Prod.ext h (Nat.add_right_cancel e)

theorem familia_iff : Familia k x u v ↔ juntas k x u v := by
  refine ⟨fun h => exacta.mpr ?_,certifica⟩
  simpa only [Nat.mod_add_div] using h (x/2^k)

def Particion (s : Finset Pt) (k x : ℕ) :=
  dos s k x ∧ ∀ p ∈ s, ∀ r ∈ s,
    SeUnen collatz (lift p x) (lift r x) ↔ Familia k x p r

theorem clasifica (hd : dos s k x) (hu : u ∈ s) (hv : v ∈ s)
    (he : ¬ SeUnen collatz (lift u x) (lift v x)) : Particion s k x := by
  have hc := dos_cubren hd hu hv (fun e => he (reunion e))
  refine ⟨hd,fun p hp r hr => Iff.trans ?_ familia_iff.symm⟩
  refine ⟨fun h => ?_,reunion⟩
  rcases hc p hp with a|a <;> rcases hc r hr with b|b
  · exact Eq.trans a (Eq.symm b)
  · exact (he (((reunion a).simetria.transita h).transita (reunion b))).elim
  · exact (he (((reunion b).simetria.transita h.simetria).transita (reunion a))).elim
  · exact Eq.trans a (Eq.symm b)

def lista (s : Finset Pt) := insert (0,0) (insert (0,1) s)

theorem distintos (h : Separados q) :
    ¬ SeUnen collatz (lift (0,0) (4*q-2)) (lift (0,1) (4*q-2)) := by
  have := h.1
  rw [levanta,levanta,add_zero,show 4*q-2+1=4*q-1 by omega]
  exact h.2

def Condiciones (s : Finset Pt) (m B q : ℕ) :=
  let x := 4*q-2
  let k := plazo m x
  Ambos q ∧ B < Parejas.diferencia k x ∧ Parejas.distancia B k x ∧
    Particion (lista s) k x

theorem descuenta (s : Finset Pt) (hm : 0<m) (B : ℕ) :
    Summable (costeQ (fun q => Separados q ∧ ¬Condiciones s m B q)) := by
  refine suma_subconjunto ?_ (serie_union Fibras.descartar
    (Parejas.traslado (serie_union (banda hm B) (dos_estados hm (lista s)))))
  rintro q ⟨hs,hc⟩
  by_cases ha : Ambos q
  · right
    by_cases hd : dos (lista s) (plazo m (4*q-2)) (4*q-2)
    · left
      refine ⟨fun e => distintos hs (reunion e),le_of_not_gt (fun h => hc ⟨ha,h,?_,?_⟩)⟩
      · exact Parejas.lejos (cabe (by have := hs.1; omega) m) h
      · exact clasifica hd (by simp [lista]) (by simp [lista]) (distintos hs)
    exact .inr hd
  exact .inl ha

theorem restricta (s : Finset Pt) (hm : 0<m) (B : ℕ)
    (hp : ∀ q, P q → Separados q) :
    Summable (costeQ P) ↔ Summable (costeQ (fun q => P q ∧ Condiciones s m B q)) := by
  refine ⟨suma_subconjunto (fun _ h => h.1),fun h => ?_⟩
  refine suma_subconjunto ?_ (serie_union h (descuenta s hm B))
  intro q hq
  by_cases ha : Condiciones s m B q
  · exact .inl ⟨hq,ha⟩
  exact .inr ⟨hp _ hq,ha⟩

theorem padre (s : Finset Pt) (hm : 0<m) (B u : ℕ) {a : ℕ} (ha : 1<a) :
    Retira u a ↔ Summable (costeQ (fun q =>
      Auditoria.borde (Marca u a) q ∧ Condiciones s m B q)) :=
  (padre_serie u ha).trans (restricta s hm B (fun _ => Parejas.marca_separa))

theorem total (s : Finset Pt) (hm : 0<m) (B : ℕ) :
    (∀ x : ℕ, 0 < x → ∃ i : ℕ, collatz^[i] x = 1) ↔
      Summable (costeQ (fun q => Separados q ∧ Condiciones s m B q)) := by
  rw [←restricta s hm B (fun _ (h : Separados _) => h), Fibras.total]
  exact ⟨Fibras.recortar,suma_subconjunto fun _ h => h.1⟩

#print axioms exacta
#print axioms familia_iff
#print axioms clasifica
#print axioms distintos
#print axioms descuenta
#print axioms restricta
#print axioms padre
#print axioms total
end TresPistas
