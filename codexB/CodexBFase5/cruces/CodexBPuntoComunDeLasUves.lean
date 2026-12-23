import CodexBCrecimientoPorAltura
import CodexBExtremosUnicos
import CodexBRedAmpliada

/- Codex B · Para dos viajeros de un grupo de las 39 plantillas
   se puede elegir un encuentro de la propia red que esté a lo
   sumo a una pieza de uno de los dos extremos. -/
namespace CodexBPuntoComunDeLasUves
open Salidas (T iterar sumar)
open CodexBTextoDeUves (enlace Pieza)
open CodexBRutaAbierta (Ruta quieta una une ultima ancho vacia anterior sin_tiempo)
open CodexBRedDeOmar (Misma generada)
open CodexBRegresaPorUves (corta)
open CodexBBifurcacionInversa (separa)
open CodexBLecturaUnica (entera)
open CodexBNudoCorto (Nudo)
open CodexBDosExcepciones (Cita)
open CodexBSufijoDeCinco (sube)
open CodexBUltimoBrazo (V)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedDePlazo (grupo toca)
open CodexBRedAmpliada (via)
open CodexBSinRadioDeEncuentro (acota)
attribute [local irreducible] T iterar QuinceMenos.pendientes

variable {x y z a b r s u v j i m n K : ℕ} {d : Pieza}

def comun (x y K : ℕ) := ∃ z≤2^28*K, (∃ n, Ruta x z n) ∧ ∃ m, Ruta y z m

theorem viaja (h : enlace d x y) :
    viajero x ∧ viajero y ∧ ∃ k≤28, iterar k x=V y := by
  cases d with
  | una r s =>
    change Cita r s 14 x y at h
    exact ⟨via h.1,via h.2.1,14,by decide,h.2.2⟩
  | dos r s =>
    change Nudo r s x y at h
    exact ⟨via h.1,via h.2.1,28,le_rfl,h.2.2.2⟩

theorem encuentro (h : enlace d x y) : toca 44 x y := by
  obtain ⟨p,q,k,t,e⟩ := viaja h
  refine ⟨p,q,k+1,by omega,1,by decide,?_⟩
  have a := CodexBNudoDeV.cuatro (CodexBEncuentroDieciseis.en q)
  rw [sumar,e]
  simp only [iterar,T,V]
  split_ifs <;> omega

theorem dentro (h : Misma x y) : grupo 44 x y :=
  generada (Relation.EqvGen.is_equivalence _) (fun e=>.rel _ _ (encuentro e)) h

theorem conserva (h : Misma x y) : viajero x ↔ viajero y := by
  apply generada (E:=fun v w=>viajero v ↔ viajero w)
    ⟨fun _=>Iff.rfl,fun g=>g.symm,fun g f=>g.trans f⟩ _ h
  exact fun e=>⟨fun _=>(viaja e).2.1,fun _=>(viaja e).1⟩

theorem cota (h : enlace d x y) (l : x≤K) : y≤2^28*K := by
  obtain ⟨_,_,k,t,e⟩ := viaja h
  have b := (acota k x).2.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) t) l)
  rw [e,V] at b
  omega

theorem cruz (p : Ruta x a i) (h : Nudo r s a z) (f : entera (.dos r s))
    (q : Ruta y b j) (g : Cita u v 14 b z) (l : x≤K) (t : y≤K) : comun x y K := by
  have e : v=s := g.2.1.2.symm.trans h.2.1.2
  subst v
  refine ⟨z,?_,⟨_,une p (una (d:=.dos r s) h)⟩,_,une q (una (d:=.una u s) g)⟩
  rcases ultima q with ⟨rfl,_⟩|⟨d,w,_,_,c,_⟩
  · exact cota (d:=.una u s) g t
  have v := (separa h f g c).2
  rw [(vacia p v).1] at l
  exact cota (d:=.dos r s) h l

theorem existe (p : Ruta x z n) (q : Ruta y z m) (l : x≤K) (t : y≤K) : comun x y K := by
  induction n using Nat.strong_induction_on generalizing z m with
  | h n ih =>
    rcases ultima p with ⟨rfl,_⟩|⟨d,a,i,v,f,h,k⟩
    · exact ⟨x,by omega,⟨_,quieta _⟩,_,q⟩
    rcases ultima q with ⟨rfl,_⟩|⟨e,b,j,w,g,s,_⟩
    · exact ⟨y,by omega,⟨_,p⟩,_,quieta _⟩
    have u : i<n := by have := ancho d;omega
    cases d with
    | una r s0 =>
      cases e with
      | una r' s' =>
        have eq := (corta f g).2.2
        subst b
        exact ih _ u h s
      | dos r' s' =>
        obtain ⟨z,l0,c,d⟩ := cruz s g w h f t l
        exact ⟨z,l0,d,c⟩
    | dos r s0 =>
      cases e with
      | una r' s' => exact cruz h f v s g l t
      | dos r' s' =>
        have eq := (CodexBNudoCorto.atras f g).2
        subst b
        exact ih _ u h s

theorem final_comun (l : x≤K) : ∃ z≤2^28*K, ∀ y≤K, Misma x y → ∃ m, Ruta y z m := by
  classical
  let Q := fun z=>∃ n, Ruta x z n
  let z := Nat.findGreatest Q (2^28*K)
  obtain ⟨n,a⟩ := Nat.findGreatest_spec (show x≤2^28*K by omega) (show Q x from ⟨0,quieta x⟩)
  refine ⟨z,Nat.findGreatest_le _,fun y t g=>?_⟩
  obtain ⟨w,i,j,p,q⟩ := g
  obtain ⟨b,k,⟨i,h⟩,j,s⟩ := existe p q l t
  have u : b≤z := Nat.le_findGreatest k (show Q b from ⟨_,h⟩)
  rcases le_total i n with d|d
  · exact ⟨_,une s (anterior h a d)⟩
  have m := (sube (anterior a h d)).1
  rw [show z=b from le_antisymm m u]
  exact ⟨j,s⟩

theorem unico (p : Ruta x z n) (q : Ruta y z n) : x=y := by
  obtain ⟨L,_,rfl,h⟩ := p
  obtain ⟨K,_,t,g⟩ := q
  exact (CodexBExtremosUnicos.ultima_V t.symm h g rfl).2

end CodexBPuntoComunDeLasUves
#print axioms CodexBPuntoComunDeLasUves.dentro
#print axioms CodexBPuntoComunDeLasUves.existe
#print axioms CodexBPuntoComunDeLasUves.final_comun
#print axioms CodexBPuntoComunDeLasUves.unico
