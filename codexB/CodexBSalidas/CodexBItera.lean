import CodexBSalidas
import ReservaSigno

/- Codex B · De un fallo a una sucesión arbitraria de salidas.
   Con una misma elección del segundo bit y del calendario se obtienen
   palabras compatibles, realizables en la casilla a cada profundidad. -/
namespace CodexBItera
open Salidas Reinicios PrecioLibre UnSigno FinDeRacha CodexBSalidas
open ReservaSigno
set_option exponentiation.threshold 2048

theorem margen {j w n s u : Nat}
    (a : 2^j≤3^w) (b : u≤16) (d : j+9≤w+s) (p : 2≤s)
    (l : 2^(n+s)≤3^n) (h : 0<n) : Margen j w n s u := by
  refine ⟨a,b,d,l,h,?_⟩
  have f : 2^(j+n)*4≤3^(w+n) := by
    rw [show 4=2^2 by decide,←Nat.pow_add,Nat.add_assoc,Nat.pow_add 2 j,Nat.pow_add 3 w]
    exact Nat.mul_le_mul a (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) l)
  have t : 3^(w+n)=3^(w+n-1)*3 := by
    rw [←Nat.pow_succ,show (w+n-1).succ=w+n by omega]
  have :=Nat.pow_pos (n:=j+n) (by decide : 0<2)
  omega

theorem inicial {H W u : Nat} (hu : u≤16)
    (h : (H=389 ∧ 246≤W) ∨ (H=390 ∧ 247≤W)) :
    Margen (H+2) (W+1) 414 153 u := by
  apply margen _ hu (by omega) (by decide) (by decide +kernel) (by decide)
  rcases h with ⟨rfl,w⟩ | ⟨rfl,w⟩
  · exact Nat.le_trans (by decide +kernel : 2^(389+2)≤(3:Nat)^(246+1))
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.le_trans (by decide +kernel : 2^(390+2)≤(3:Nat)^(247+1))
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem largo {s n : Nat} (h : 2*s≤n) : 2^(n+s)≤3^n := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
  rw [show 2*s+d+s=3*s+d by omega,Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

def reserva (s a : Nat) := s+2-a

theorem siguiente {j w n s u a l : Nat} (m : Margen j w n s u) (ha : a<2)
    (p : 2≤s) (h : 2*reserva s a≤l) :
    Margen (j+n+4) (w+n+2+a) l (reserva s a) u := by
  have p' : 2≤reserva s a := by unfold reserva; omega
  apply margen _ m.tritos (by have :=m.pares; unfold reserva; omega) p' (largo h) (by omega)
  have r:=Nat.le_of_lt m.reloj
  have t:=Nat.mul_le_mul r (by decide : 2^4≤3^3)
  rw [←Nat.pow_add,←Nat.pow_add] at t
  exact Nat.le_trans t (Nat.pow_le_pow_right (by decide) (by have :=m.pos; omega))

theorem divide {k Z : Nat} (a : peso k Z=k) : 3^k∣iterar k Z+1 := by
  apply Nat.Coprime.dvd_of_dvd_mul_left
    (Nat.Coprime.pow_left k (Nat.Coprime.pow_right k (by decide : Nat.Coprime 3 2)))
  rw [unos a]
  exact Nat.dvd_mul_right _ _

def espera (extra : Nat → Nat) (s a : Nat) : Nat :=
  2*reserva s a+extra s+2

/-- Tras la primera salida se usa siempre 01. Se puede alargar cada
    racha de manera independiente porque la reserva aumenta al salir. -/
def programa (extra : Nat → Nat) (s a : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => 0::a::(List.replicate (espera extra s a) 1 ++ programa extra (reserva s a) 1 m)

theorem letras {a : Nat} (ha : a<2) (extra : Nat → Nat) (s b : Nat) :
    ∀ d ∈ programa extra s a b, d<2 := by
  induction b generalizing a s with
  | zero => simp [programa]
  | succ b ih =>
    intro d hd
    simp only [programa,List.mem_cons,List.mem_append,List.mem_replicate] at hd
    have :=ih (a:=1) (by decide) (reserva s a) d
    rcases hd with rfl|rfl|h|h
    · decide
    · exact ha
    · omega
    exact this h

theorem separa {k Z : Nat} {v : List Nat}
    (h : lee Z (List.replicate k 1 ++ v)) :
    peso k Z=k ∧ lee (iterar k Z) v := by
  induction k generalizing Z with
  | zero => simpa [peso,iterar] using h
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,lee] at h
    obtain ⟨a,b⟩:=ih h.2
    rw [peso,h.1,a,iterar]
    exact ⟨by omega,b⟩

/-- J y W son fecha y peso justo antes de la primera salida elegida. -/
def abierto (J W u x V i : Nat) : Prop :=
  ¬cierre (J+i) (W+peso i V) u x (iterar i V)

theorem fin {j w n s u x V a : Nat} (m : Margen j w n s u) (p : 2≤s) (ha : a<2)
    (z : 3^(n+2)∣V+1) (h : hueco (j+n) (w+n+1) u x V a)
    (extra : Nat → Nat) (r : Nat) (leeV : lee V (programa extra s a r)) :
    abierto (j+n) (w+n+1) u x V (programa extra s a r).length := by
  induction r generalizing j w n s V a with
  | zero =>
    change ¬cierre (j+n) (w+n+1) u x V
    rintro (d|⟨l,t⟩)
    · exact h.1 d
    rcases show a=0 ∨ a=1 by omega with q|q
    · exact h.2.1 q l
    exact h.2.2 q t
  | succ r ih =>
    rw [programa,lee,lee] at leeV
    obtain ⟨f,g,l⟩:=leeV
    obtain ⟨t,b⟩:=separa l
    let e:=2*reserva s a+extra s
    let k:=e+2
    let Y:=iterar k (T (T V))
    have m':=siguiente (l:=e) m ha p (by unfold e; omega)
    have d:=CodexBSalidas.paso m z f g t h
    change faltaDR (j+n+(k+2)) (w+n+1+(k+a)) u x Y at d
    have p' : 2≤reserva s a := by unfold reserva; omega
    have y : hueco (j+n+4+e) (w+n+2+a+e+1) u x Y 1 := by
      rw [show j+n+4+e=j+n+(k+2) by unfold k; omega,
          show w+n+2+a+e+1=w+n+1+(k+a) by unfold k; omega]
      exact ⟨d.1,by simp,fun _ => d.2⟩
    have q:=ih m' p' (by decide : 1<2) (divide t) y b
    let L:=(programa extra (reserva s a) 1 r).length
    have v : (programa extra s a (r+1)).length=k+2+L := by
      rw [programa,List.length_cons,List.length_cons,List.length_append,List.length_replicate]
      unfold L k e espera
      omega
    have wv : peso (k+2) V=k+a := by
      change peso k (T (T V))=k at t
      rw [peso,peso,f,g,t]
      omega
    unfold abierto at q ⊢
    rw [v,IntervaloVisita.suma,sumar (k+2) L V,wv,
        show j+n+(k+2+L)=j+n+4+e+L by unfold k; omega,
        show w+n+1+(k+a+peso L (iterar (k+2) V))=w+n+2+a+e+1+peso L (iterar (k+2) V)
          by unfold k; omega]
    exact q

theorem unidad {V : Nat} (h : V%3≠0) : T V%3≠0 := by
  unfold T
  split <;> omega

theorem previos {J W u x V l : Nat} (a : 0<W) (b : V%3≠0)
    (h : abierto J W u x V l) : ∀ i≤l, abierto J W u x V i := by
  have r : ∀ t, iterar t V%3≠0 := by
    intro t
    induction t with
    | zero => exact b
    | succ t ih =>
      rw [(agrega t V).1]
      exact unidad ih
  induction l with
  | zero =>
    intro i hi
    rwa [show i=0 by omega]
  | succ l ih =>
    intro i hi
    by_cases e : i=l+1
    · rwa [e]
    apply ih _ i (by omega)
    intro f
    have g:=persiste f (by omega) (r l)
    unfold abierto at h
    rw [(agrega l V).1,(agrega l V).2,←Nat.add_assoc J,←Nat.add_assoc W] at h
    exact h g

#print axioms inicial
#print axioms fin
#print axioms previos

def sinCierre (u x i : Nat) : Prop := ¬cierre i (peso i x) u x (iterar i x)

theorem casillas {j w n s u x a : Nat} (m : Margen j w n s u) (p : 2≤s)
    (ha : a<2) (w0 : 0<w) (hw : peso (j+n) x=w+n+1)
    (z : 3^(n+2)∣iterar (j+n) x+1)
    (h : hueco (j+n) (w+n+1) u x (iterar (j+n) x) a)
    (extra : Nat → Nat) (r : Nat) :
    let J:=j+n
    let v:=programa extra s a r
    ∃ b<2^v.length, ∀ t,
      let y:=x+2^J*3^u*(b+2^v.length*t)
      lee (iterar J y) v ∧ ∀ i≤v.length, sinCierre u y (J+i) := by
  let J:=j+n
  let v:=programa extra s a r
  obtain ⟨b,e,f⟩:=ReservaSigno.casilla (j:=J) (x:=x) (a:=3^u)
    (by simpa using ReservaSigno.multiplicar 1 u (by decide)) v (letras ha extra s r)
  refine ⟨b,e,fun t => ⟨f t,?_⟩⟩
  let q:=b+2^v.length*t
  let y:=x+2^J*3^u*q
  have l : lee (iterar J y) v := f t
  have eq : iterar J y=iterar J x+3^(w+n+1+u)*q ∧ peso J y=w+n+1 := by
    unfold y J
    rw [Nat.mul_assoc, (alzar _ _ _).1, (alzar _ _ _).2,hw, Nat.pow_add 3 (w+n+1),Nat.mul_assoc]
    exact ⟨rfl,rfl⟩
  have z' : 3^(n+2)∣iterar J y+1 := by
    rw [eq.1,Nat.add_right_comm]
    apply Nat.dvd_add z
    apply Nat.dvd_mul_right_of_dvd
    exact Nat.pow_dvd_pow 3 (by omega)
  have h' : hueco J (w+n+1) u y (iterar J y) a := by
    rw [eq.1]
    unfold y
    rw [Nat.mul_assoc]
    exact h.subir (by omega) q
  have g:=fin m p ha z' h' extra r l
  have hv : iterar J y%3≠0 := by
    have :=Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 1≤n+2 by omega)) z'
    rw [Nat.pow_one] at this
    omega
  intro i hi
  change sinCierre u y (J+i)
  unfold sinCierre
  rw [sumar J i,IntervaloVisita.suma J i,eq.2]
  exact previos (by omega) hv g i hi

/-- H es la fecha anterior a los 416 unos. El representante x ya incluye
    esos unos, con el cero de la excepción de F4-258 antes de H si procede. -/
theorem arbitrarias {H u x : Nat} (hu : u≤16)
    (base : (H=389 ∧ 246≤peso H x) ∨ (H=390 ∧ 247≤peso H x))
    (cola : peso 416 (iterar H x)=416) (h : sinCierre u x (H+416)) :
    ∃ a<2, ∀ (extra : Nat → Nat) (r : Nat),
      let J:=H+416
      let v:=programa extra 153 a r
      ∃ b<2^v.length, ∀ t,
        let y:=x+2^J*3^u*(b+2^v.length*t)
        lee (iterar J y) v ∧ ∀ i≤v.length, sinCierre u y (J+i) := by
  have m:=inicial hu base
  have e : H+2+414=H+416 := by omega
  have eq : peso (H+2+414) x=peso H x+1+414+1 := by
    rw [e,IntervaloVisita.suma H 416,cola]
  have d : 3^(414+2)∣iterar (H+2+414) x+1 := by
    rw [e,sumar H 416]
    exact divide cola
  unfold sinCierre at h
  rw [←e,eq] at h
  obtain ⟨a,ha,g⟩:=elige h
  refine ⟨a,ha,fun extra r => ?_⟩
  have z:=casillas m (by decide) ha (by omega) eq d g extra r
  rw [e] at z
  exact z

#print axioms casillas
#print axioms arbitrarias
end CodexBItera
