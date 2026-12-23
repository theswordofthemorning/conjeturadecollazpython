import CodexBFinito

/- Codex B · En una fila n, la salida de n a techo 2n-1 detecta
   exactamente el nacimiento de un ciclo cuyo máximo es 2n. -/
namespace CodexBVuelta
open Salidas IgualdadIdentitaria CodexBVisita CodexBPrimerExceso CodexBTechoFisico CodexBIdentidad
open CodexBFinito CodexBFila CodexBEntrada CodexBPermanencia
variable {x y z n b d i : ℕ}

def Vuelta (n : ℕ) : Prop := Fila n ∧ salida (2*n-1) n=2*n
instance (n : ℕ) : Decidable (Vuelta n) := by unfold Vuelta;infer_instance

theorem sale (a : Fila n) : Vuelta n ↔ Sale (2*n-1) n (2*n) := by
  have k : n%3=1 := a
  rw [Vuelta,sale_iff]
  exact ⟨fun h=>⟨by rw [h.2];omega,h.2⟩,fun h=>⟨a,h.2⟩⟩

theorem repite (a : Vuelta n) : Periodico (2*n) ∧ Identicos n (2*n) := by
  obtain ⟨i,e,_⟩ := hasta ((sale a.1).mp a)
  exact ⟨⟨i,by rw [iterar,show T (2*n)=n by simp [T],e]⟩,
    (shortcut _ _).mpr ⟨i,0,e⟩⟩

theorem cumbre (a : Vuelta n) (i : ℕ) : iterar i (2*n)≤2*n := by
  obtain ⟨d,f,k⟩ := hasta ((sale a.1).mp a)
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact le_rfl
    | succ j =>
      rw [iterar,show T (2*n)=n by simp [T]]
      by_cases q : j<d
      · exact (k j q).trans (by omega)
      obtain ⟨r,t⟩ := Nat.exists_eq_add_of_le (show d≤j by omega)
      rw [t,sumar,f]
      exact ih r (by omega)

theorem fila_maxima (p : 0<x) (c : Periodico x) (k : ∀ i, iterar i x≤x) :
    ∃ n, Vuelta n ∧ x=2*n := by
  have u : T x≤x := k 1
  have g : x%2=0 := by unfold T at u;split at u <;> omega
  obtain ⟨j,e⟩ := c
  have v := k j
  have h := e
  rw [CodexBVisita.paso] at h
  have w : x%3=2 := by unfold T at h;split at h <;> omega
  have q : Fila (x/2) := by unfold Fila;omega
  have t : x=2*(x/2) := by omega
  refine ⟨x/2,(sale q).mpr ?_,t⟩
  rw [←t,←show T x=x/2 by rw [T,ite_eq_left g]]
  obtain ⟨z,b⟩ := cruza (i:=j) (x:=T x)
    (show x-1<iterar j (T x) by rw [←iterar,e];omega)
  obtain ⟨l,f,_⟩ := hasta b
  have r := k (l+1)
  rw [iterar,f] at r
  have := CodexBPrimerExceso.mayor b
  have hzx : z=x := by omega
  rwa [hzx] at b

theorem la_mayor (a : 0<x) (c : Periodico x) : ∃ n, Vuelta n ∧ Identicos x (2*n) := by
  obtain ⟨k,r⟩ := c
  obtain ⟨i,_,l⟩ := Finset.exists_max_image (Finset.range (k+1))
    (fun j=>iterar j x) ⟨0,by simp⟩
  have f (d : ℕ) : iterar d x≤iterar i x := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases e : d<k+1
      · exact l _ (Finset.mem_range.mpr e)
      obtain ⟨j,u⟩ := Nat.exists_eq_add_of_le (show k+1≤d by omega)
      rw [u,sumar,r]
      exact ih j (by omega)
  have v (j : ℕ) : iterar j (iterar i x)≤iterar i x := by rw [←sumar];exact f _
  obtain ⟨n,g,t⟩ := fila_maxima (BasesPadres.positivo _ _ a) (CodexBEntrada.despues (show Periodico x from ⟨k,r⟩) i) v
  exact ⟨n,g,(shortcut _ _).mpr ⟨i,0,t⟩⟩

theorem misma_clase (a : Fila n) : Identicos (G n) n := by
  obtain ⟨k,⟨y,p⟩,g⟩ := asociado a
  have j : n%3=1 := k
  rw [show 2*n-1+1=2*n by omega] at g
  by_cases e : y=2*n
  · subst y
    obtain ⟨d,f,_⟩ := hasta p.2.2.1
    exact (shortcut _ _).mpr ⟨d+1,0,by rw [CodexBVisita.paso,f];simp [T,iterar]⟩
  have q := (rival p (by rwa [show 2*n-1+1=2*n by omega]) (by omega)).1
  rw [show 2*n-1+1=2*n by omega] at q
  obtain ⟨i,f,_⟩ := hasta p.2.2.1
  have l : Sale (2*n) n y := by
    cases q with
    | fuera t => omega
    | dentro _ r => simpa [T] using r
  obtain ⟨d,w,_⟩ := hasta l
  exact QuinceMenos.encuentro (f.trans w.symm)

theorem unico_en_clase {m : ℕ} (a : Vuelta n) (p : Vuelta m) (e : Identicos n m) : n=m := by
  have s := (repite a).2
  have t := (repite p).2
  have j := identicos_trans (identicos_symm s) (identicos_trans e t)
  obtain ⟨i,f⟩ := llega (repite p).1 j
  obtain ⟨d,g⟩ := llega (repite a).1 (identicos_symm j)
  have u := cumbre a i
  have v := cumbre p d
  rw [f] at u
  rw [g] at v
  omega

theorem unidad : Vuelta 1 := by decide +kernel

theorem ciclos :
    (∀ n, Vuelta n → n=1) ↔ ∀ y, 0<y → Repite y → Identicos y 1 := by
  constructor
  · rintro h y hy ⟨i,p⟩
    obtain ⟨n,r,e⟩ := la_mayor (BasesPadres.positivo i y hy) p
    have a := identicos_trans (QuinceMenos.adelante i y) (identicos_trans e (identicos_symm (repite r).2))
    rwa [h n r] at a
  intro h n p
  have f : n%3=1 := p.1
  have r := (clase (repite p).2).mpr ⟨0,(repite p).1⟩
  exact unico_en_clase p unidad (h n (by omega) r)

theorem criterio : Collatz ↔
    (∀ x, Admite x → ∃ n, Fila n ∧ G n=x) ∧ (∀ n, Vuelta n → n=1) := by
  rw [CodexBCorrespondencia.criterio,CodexBCorrespondencia.solo_uno,ciclos]
  exact and_congr_left (fun _=>forall_congr' (fun _ => forall_congr' (fun p=>(CodexBFinito.misma_imagen p).symm)))

end CodexBVuelta

#print axioms CodexBVuelta.repite
#print axioms CodexBVuelta.cumbre
#print axioms CodexBVuelta.fila_maxima
#print axioms CodexBVuelta.misma_clase
#print axioms CodexBVuelta.unico_en_clase
#print axioms CodexBVuelta.criterio
