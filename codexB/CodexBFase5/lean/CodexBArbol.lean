import CodexBCorrespondencia
import CodexBFijo

/- Codex B · Los sitios t que dejan una fila y el número de veces
   que un mismo origen sirve de extremo menor. -/
namespace CodexBArbol
open Salidas IgualdadIdentitaria CodexBIdentidad CodexBVisita CodexBFila
open CodexBEntrada CodexBCorrespondencia
variable {n x t i j h : ℕ}

def Sitio (t : ℕ) : Prop := t%3=2 ∨ t%6=1
instance (y : ℕ) : Decidable (Sitio y) := by unfold Sitio;infer_instance
def sitio (n : ℕ) := if n%2=1 then n else n/2
def Da (x n : ℕ) : Prop := Fila n ∧ menor n=x
def SinCota (x : ℕ) : Prop := ∀ B, ∃ n, Da x n ∧ B<n

theorem ida (a : Fila n) :
    Sitio (sitio n) ∧ clave (sitio n)=n ∧ sitio n≤n ∧ n≤2*sitio n := by
  unfold Sitio sitio clave
  unfold Fila at a
  split_ifs <;> omega

theorem vuelta (a : Sitio t) : Fila (clave t) ∧ sitio (clave t)=t := by
  unfold Fila sitio clave
  unfold Sitio at a
  split_ifs <;> omega

theorem en_dos (a : t%3≠0) : Sitio t ∨ Sitio (T t) := by
  unfold Sitio T
  split <;> omega

theorem cobro (a : Fila n) : menor n=owner (sitio n) := by
  unfold sitio
  split
  · exact (impar_fila a ‹_›).2
  exact (par a (by omega)).2.2.2.1

theorem ambos (a : Fila n) :
    hits (sitio n) (mayor n) ∧ hits (sitio n) (menor n) := by
  refine ⟨?_,by rw [cobro a];exact reaches _⟩
  have l : hits (sitio n) (izq n) := by
    rcases Nat.mod_two_eq_zero_or_one n with e|e
    · obtain ⟨k,b,_⟩ := par a e
      rw [b]
      obtain ⟨d,r⟩ := reaches (CodexBVertice.impar n)
      exact ⟨d+1,by rw [CodexBVisita.paso,r,(CodexBVertice.brazos k).2.2.1];simp [sitio,e]⟩
    rw [(impar_fila a e).1]
    exact ⟨0,by simp [sitio,e,iterar]⟩
  have r : hits (sitio n) (der n) := by
    obtain ⟨d,k⟩ := reaches (2*n)
    have v : iterar (d+1) (der n)=n := by rw [der,CodexBVisita.paso,k];simp [T]
    unfold sitio
    split
    · exact ⟨_,v⟩
    exact ⟨d+1+1,by rw [CodexBVisita.paso,v,T];split <;> omega⟩
  unfold mayor
  rcases le_total (izq n) (der n) with e|e
  · rwa [max_eq_right e]
  rwa [max_eq_left e]

theorem identidad (a : Fila n) :
    Identicos (mayor n) (menor n) ∧ Identicos n (menor n) := by
  obtain ⟨⟨i,u⟩,⟨j,v⟩⟩ := ambos a
  refine ⟨QuinceMenos.encuentro (u.trans v.symm),?_⟩
  have p : hits (sitio n) n := by
    unfold sitio
    split
    · exact ⟨0,rfl⟩
    exact ⟨1,by change T n=_;unfold T;split <;> omega⟩
  obtain ⟨k,e⟩ := p
  exact QuinceMenos.encuentro (e.trans v.symm)

theorem menor_estricto (_a : Fila n) (q : ¬Empate n) : menor n < mayor n := by
  unfold menor mayor
  unfold Empate at q
  omega

/-- Al recorrer aristas estrictas hasta el mínimo nunca se cambia de clase. -/
inductive Baja : ℕ → ℕ → Prop where
  | fin (x : ℕ) (m : Raices.Minimo x) : Baja x x
  | paso {n y : ℕ} (a : Fila n) (q : ¬Empate n) (b : Baja (menor n) y) : Baja (mayor n) y

theorem termina (p : Admite x) : Baja x (label x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have hx : 0<x := by have := p.1;omega
    by_cases m : Raices.Minimo x
    · obtain ⟨a,e,_⟩ := label_spec hx
      rw [←una m a e]
      exact .fin _ m
    obtain ⟨n,k,q,g⟩ := (sin_empate_iff p).mpr m
    subst x
    have f := (cotas k).2.1
    have l := ih _ (menor_estricto k q) f
    have y : 0<menor n := by have := f.1;omega
    rw [(label_complete hx y).mp (identidad k).1]
    exact .paso k q l

theorem segmento (p : 0<x) (a : Primera x h) :
    owner (iterar i x)=x ↔ i<h := by
  constructor
  · intro e
    by_contra! k
    have b := antes x k
    have c := (first x _ (BasesPadres.positivo h x p)).mp a.1
    omega
  intro l
  exact le_antisymm (tramite _ _)
    (le_of_not_gt (fun f=>a.2 _ l ((first x _ (BasesPadres.positivo i x p)).mpr f)))

theorem distintos (p : 0<x) (a : Primera x h) (f : i<h) (g : j<h)
    (e : iterar i x=iterar j x) : i=j := by
  have d {r s : ℕ} (l : r<s) (b : s<h) (u : iterar r x=iterar s x) : False := by
    have c : iterar (r+(h-s)) x=iterar h x := by
      rw [sumar,u,←sumar,show s+(h-s)=h by omega]
    have v := (segmento (i:=r+(h-s)) p a).mpr (by omega)
    rw [c] at v
    have := (segmento p a).mp v
    omega
  rcases lt_trichotomy i j with b|b|b
  · exact False.elim (d b g e)
  · exact b
  exact False.elim (d b f e.symm)

theorem da_iff (p : 0<x) (a : Primera x h) :
    Da x n ↔ Fila n ∧ ∃ i<h, iterar i x=sitio n := by
  constructor
  · rintro ⟨k,e⟩
    rw [cobro k] at e
    obtain ⟨i,g⟩ := reaches (sitio n)
    rw [e] at g
    exact ⟨k,i,(segmento p a).mp (by rw [g,e]),g⟩
  rintro ⟨k,i,l,g⟩
  exact ⟨k,by rw [cobro k,←g];exact (segmento p a).mpr l⟩

theorem sin_cota (p : 0<x) : SinCota x ↔
    Raices.Minimo x ∧ Function.Injective (fun i=>iterar i x) := by
  constructor
  · intro b
    constructor
    · rw [min_iff p]
      rintro ⟨h,a⟩
      let R := ∑ i ∈ Finset.range h, 2*iterar i x
      obtain ⟨n,k,l⟩ := b R
      obtain ⟨w,i,j,g⟩ := (da_iff p a).mp k
      have s : 2*iterar i x≤R := Finset.single_le_sum
        (f:=fun i=>2*iterar i x) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr j)
      have t := (ida w).2.2.2
      rw [g] at s
      omega
    rw [←fuga]
    rintro ⟨i,k,e⟩
    obtain ⟨R,l⟩ := CodexBFijo.cota_orbita x e (by omega)
    obtain ⟨n,⟨w,t⟩,q⟩ := b (2*R)
    obtain ⟨d,g⟩ := (ambos w).2
    rw [t] at g
    have a := l d
    rw [g] at a
    have := (ida w).2.2.2
    omega
  rintro ⟨a,g⟩ B
  have u : ∃ d, 2*B<iterar (d+1) x := by
    by_contra! l
    have k : Function.Injective (fun d=>iterar (d+1) x) :=
      fun _ _ h=>Nat.succ.inj (g h)
    have j := Finset.card_le_card
      (show (Finset.range (2*B+2)).image (fun d=>iterar (d+1) x) ⊆ Finset.range (2*B+1) from by
        intro z hz
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_range.mpr (by have := l i;omega))
    rw [Finset.card_image_of_injective _ k,Finset.card_range,Finset.card_range] at j
    omega
  obtain ⟨d,r⟩ := u
  have v : ∃ i, Sitio (iterar i x) ∧ B<iterar i x := by
    rcases en_dos (trito (cumple a).1 d) with q|q
    · exact ⟨_,q,by omega⟩
    · exact ⟨d+1+1,by rw [CodexBVisita.paso];exact q,
        by rw [CodexBVisita.paso];unfold T;split <;> omega⟩
  obtain ⟨i,t,l⟩ := v
  obtain ⟨k,q⟩ := vuelta t
  exact ⟨_,⟨k,by rw [cobro k,q]; exact de_minimo a ⟨i,rfl⟩⟩,
    by have := (ida k).2.2.1;omega⟩

theorem falta_iff (a : Admite x) : (¬∃ n, Fila n ∧ mayor n=x) ↔ SinCota x := by
  rw [ausente a,sin_cota (by have := a.1;omega)]

end CodexBArbol

#print axioms CodexBArbol.identidad
#print axioms CodexBArbol.termina
#print axioms CodexBArbol.distintos
#print axioms CodexBArbol.da_iff
#print axioms CodexBArbol.sin_cota
#print axioms CodexBArbol.falta_iff
