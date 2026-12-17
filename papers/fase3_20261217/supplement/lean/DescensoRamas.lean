/- Reunir 2n−1 con un impar menor usando H en una sola parte módulo cinco. -/
import BandaEscalas

namespace Ramas
open Salidas Copa Banda SaltoTrece SieteRelojes

def Parte (c a : Nat) := a%5=c ∨ (a+c)%5=0

def Saltos (c x : Nat) :=
  (c=0 ∧ x%15=11) ∨ (c=1 ∧ (x%15=8 ∨ x%15=14)) ∨
    (c=2 ∧ (x%15=2 ∨ x%15=5))

def Reuniones (c : Nat) := ∀ a, 0<a → Parte c a → Une a (2*a)

theorem signo {c : Nat} (hc : c≤2) (a : Nat) (ha : Parte c (2*a)) :
    Parte c (3*a) := by
  unfold Parte at *
  omega

theorem transportar {c : Nat} (hc : c≤2) (k v : Nat) (hp : Parte c (2^k*v)) :
    Parte c (3^k*v) := by
  induction k generalizing v with
  | zero => exact hp
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at hp
    have hh := signo hc _ hp
    rw [Nat.mul_left_comm] at hh
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact ih _ hh

theorem resto {c m : Nat} (hc : c≤2) (hm : m%4=3) (hp : Parte c m) (i : Nat) :
    Saltos c ((9^i*(3*m))/4) := by
  have hq : (9^i*(3*m))%5=(3*m)%5 ∨ (9^i*(3*m)+3*m)%5=0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.pow_succ',Nat.mul_assoc]
      omega
  have hl := lugar m i hm
  unfold Parte at hp
  unfold Saltos
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with h|h|h <;> omega

theorem suficientes {c : Nat} (hc : c≤2) (h : ∀ x, Saltos c x → Acierto x) :
    Reuniones c := by
  intro a ha hp
  obtain ⟨k,v,he,hv⟩ := descomponer a ha
  rw [he] at hp ⊢
  have hm : (3^k*v)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,hv]; simp
  have h1 := comun _ hm (fun hr i _ => h _ (resto hc hr (transportar hc k v hp) i))
  have h2 := mover k (2*v) (by omega)
  rw [Nat.mul_left_comm (2^k), Nat.mul_left_comm (3^k)] at h2
  exact (mover k v (by omega)).encadena (h1.encadena h2.inv)

abbrev Afin := Nat × Nat

def valor (p : Afin) (v : Nat) := p.1*v+p.2

def Acepta (f : Afin → Bool) (v : Nat) :=
  ∀ p, 0<p.2 → f p=true → Une (valor p v) (2*valor p v)

def autorizada (c : Nat) (p : Afin) : Bool :=
  p.1%5 == 0 && (p.2%5 == c || (p.2+c)%5 == 0)

theorem ver_resto (c : Nat) (p : Afin) (v : Nat) (hf : autorizada c p=true) :
    Parte c (valor p v) := by
  simp only [autorizada, Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hf
  have hz : p.1*v%5=0 := by rw [Nat.mul_mod,hf.1]; simp
  unfold Parte valor
  omega

theorem aceptar {c : Nat} (h : Reuniones c) (v : Nat) : Acepta (autorizada c) v := by
  intro p hp hf
  exact h _ (by unfold valor; omega) (ver_resto c p v hf)

def avance (f : Afin → Bool) (p q : Afin) : Bool :=
  (q.1 == 4*p.1 && q.2+1 == 4*p.2) ||
  (2*q.1 == 3*p.1 && 2*q.2 == 3*p.2) ||
  (4*q.1 == 3*p.1 && 4*q.2 == 3*p.2+1) ||
  (f p &&
   ((q.1 == 2*p.1 && q.2 == 2*p.2) || (q.1 == 3*p.1 && q.2 == 3*p.2)))

theorem sentido {f : Afin → Bool} (p q : Afin) (v : Nat)
    (h : Acepta f v) (hp : 0<p.2) (hh : avance f p q = true) : Une (valor p v) (valor q v) := by
  simp only [avance,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hh
  unfold valor
  rcases hh with ((⟨ha,hb⟩|⟨ha,hb⟩)|⟨ha,hb⟩)|⟨hf,hc⟩
  · rw [ha,Nat.mul_assoc]
    exact menos (by omega)
  · have he := congrArg (fun a => a*v) ha
    simp only [Nat.mul_assoc] at he
    exact cambio ((p.1*v+p.2)/2) (by omega)
  · have he := congrArg (fun a => a*v) ha
    simp only [Nat.mul_assoc] at he
    exact mas ((p.1*v+p.2)/4) (by omega)
  · have hg := h p hp hf
    unfold valor at hg
    rcases hc with ⟨e1,e2⟩|⟨e1,e2⟩
    · rw [e1,Nat.mul_assoc,e2,← Nat.mul_add]
      exact hg
    · rw [e1,Nat.mul_assoc,e2,← Nat.mul_add]
      exact hg.encadena (doble_triple _ (by omega))

def arista (f : Afin → Bool) (p q : Afin) : Bool :=
  (0 < p.2) && (0 < q.2) && (avance f p q || avance f q p)

theorem localmente {f : Afin → Bool} (p q : Afin) (v : Nat)
    (h : Acepta f v) (hh : arista f p q = true) : Une (valor p v) (valor q v) := by
  simp only [arista,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hh
  rcases hh with ⟨⟨hp,hq⟩,hf|hf⟩
  · exact sentido p q v h hp hf
  · exact (sentido q p v h hq hf).inv

def valido (f : Afin → Bool) (p z : Afin) : List Afin → Bool
  | [] => arista f p z
  | q::qs => arista f p q && valido f q z qs

theorem encadenar {f : Afin → Bool} (p z : Afin) (v : Nat) (qs : List Afin)
    (h : Acepta f v) (hh : valido f p z qs=true) : Une (valor p v) (valor z v) := by
  induction qs generalizing p with
  | nil => exact localmente _ _ _ h hh
  | cons q qs ih =>
    rw [valido, Bool.and_eq_true] at hh
    exact (localmente p q v h hh.1).encadena (ih _ hh.2)

def Cae (n : Nat) := ∃ y, 0<y ∧ y<n ∧ Une n y

def Familia (c a b : Nat) :=
  ∀ v, 1<a*v+b → Reuniones c → Cae (a*v+b)

theorem certificado {c a b : Nat} (z : Afin) (qs : List Afin)
    (hh : valido (autorizada c) (a,b) z qs=true)
    (hm : 0<z.2 ∧ z.1≤a ∧ (z.2<b ∨ (z.2=b ∧ b=1 ∧ z.1<a))) :
    Familia c a b := by
  intro v hv h
  refine ⟨valor z v,?_,?_,encadenar (a,b) z v qs (aceptar h v) hh⟩
  · unfold valor
    omega
  · unfold valor
    have hl := Nat.mul_le_mul_right v hm.2.1
    rcases hm.2.2 with he|⟨he,hb,ha⟩
    · omega
    · have hp : 0<v := by
        by_cases h0 : v=0
        · rw [h0,Nat.mul_zero] at hv
          omega
        omega
      have := Nat.mul_lt_mul_of_pos_right ha hp
      omega

theorem ramas_paridad (a b v : Nat) :
    a*v+b=2*a*(v/2)+b ∨ a*v+b=2*a*(v/2)+(b+a) := by
    have hh := congrArg (fun n => a*n) (Nat.mod_add_div v 2)
    simp only [Nat.mul_add, Nat.mul_left_comm a 2,← Nat.mul_assoc] at hh
    rcases (show v%2=0 ∨ v%2=1 by omega) with hr|hr <;> rw [hr] at hh <;> simp at hh <;> omega

theorem partir {c a b : Nat} (he : Familia c (2*a) b)
    (ho : Familia c (2*a) (b+a)) : Familia c a b := by
  intro v hv h
  have eq := ramas_paridad a b v
  rcases eq with e|e
  · rw [e] at hv ⊢
    exact he _ hv h
  · rw [e] at hv ⊢
    exact ho _ hv h

theorem concluir {c : Nat} (hd : ∀ n, 1<n → Reuniones c → Cae n) (hr : Reuniones c) :
    ∀ x, 0<x → Llega x := by
  have h1 : ∀ n, 0<n → Une n 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases h : n=1
      · rw [h]; exact identidad _
      obtain ⟨y,hy,hl,he⟩ := hd n (by omega) hr
      exact he.encadena (ih y hl hy)
  intro x hx
  apply hasta hx _ x hx (by omega)
  intro n hl _
  exact (h1 n (by omega)).encadena (h1 (2*n) (by omega)).inv

#print axioms certificado
#print axioms concluir

theorem cubrir {c : Nat} (ht : ∀ b, 0<b → b≤15 → Familia c 15 b)
    (n : Nat) (hn : 1<n) (hr : Reuniones c) : Cae n := by
  let b := (n-1)%15+1
  have he : 15*((n-1)/15)+b=n := by omega
  have hg := ht b (by omega) (by omega) ((n-1)/15) (by omega) hr
  rwa [he] at hg

end Ramas
