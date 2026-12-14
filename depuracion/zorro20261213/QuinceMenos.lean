/- El mismo módulo del certificado de Ratón. Tres clases binarias se
   resuelven dejando variar los tiempos tras el paso 16 del atajo. -/
import Contraofensiva
import Reinicios
import TresCimas

namespace QuinceMenos
open IgualdadIdentitaria Salidas

theorem adelante (i x : Nat) : Identicos x (iterar i x) := by
  induction i generalizing x with
  | zero => exact identicos_refl _
  | succ i ih =>
    rw [iterar]
    refine identicos_trans (m := T x) ?_ (ih _)
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · exact ⟨1,0,by simp [camino, IgualdadIdentitaria.paso, T, h]⟩
    · refine ⟨2,0,?_⟩
      rw [camino,camino,camino,camino,paso_impar h,paso_par (by omega)]
      simp [T,h]

theorem encuentro {i j n m : Nat} (h : iterar i n=iterar j m) : Identicos n m := by
  have hi := adelante i n
  rw [h] at hi
  exact identicos_trans hi (identicos_symm (adelante j m))

theorem par {n l r i j a : Nat} (hl : 0<l ∧ l<n) (hr : 0<r ∧ r<n)
    (h : iterar 16 n+1=3*a) (iz : iterar i l+1=a) (de : iterar j r+1=9*a) :
    ∃ m, 1≤m ∧ m<n ∧ Identicos n m := by
  obtain ⟨s,q,ha,hq⟩ := Cimas.quita (show a>0 by omega)
  rcases Cimas.alterna (iterar i l) (iterar 16 n) (iterar j r) s q
      (iz.trans ha) (by omega) (by omega) hq with u|u
  · exact ⟨l,hl.1,hl.2,encuentro (i:=16+(s+2)) (j:=i+(s+2)) (by rw [sumar,sumar i,u])⟩
  · exact ⟨r,hr.1,hr.2,encuentro (i:=16+(s+2)) (j:=j+(s+2)) (by rw [sumar,sumar j,u])⟩

theorem afin {k r s x : Nat} (h : iterar k r = x ∧ Reinicios.peso k r = s)
    (b t : Nat) :
    iterar k (r+2^k*b*t) = x + (3^s*b)*t := by
  rw [Nat.mul_assoc,(Reinicios.alzar k r (b*t)).1,h.1,h.2,Nat.mul_assoc]

def nueva (r : Nat) : Bool :=
  r%65536==39423 || r%65536==52223 || r%65536==59135

theorem tres_filas (n : Nat) (h : nueva n=true) :
    ∃ m, 1≤m ∧ m<n ∧ Identicos n m := by
  let t := n/65536
  have hn : n=n%65536+65536*t := (Nat.mod_add_div _ _).symm
  simp only [nueva,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (h|h)|h
  · rw [h] at hn
    rw [hn]
    apply par (l:=35521+59049*t) (r:=9855+16384*t) (i:=0) (j:=14)
        (a:=35522+59049*t) (by omega) (by omega)
    · have eq := afin (k:=16) (r:=39423) (s:=11) (x:=106565) (by decide +kernel) 1 t
      change iterar 16 (39423+65536*t)=106565+177147*t at eq
      omega
    · rw [iterar]
      omega
    · have eq := afin (k:=14) (r:=9855) (s:=12) (x:=319697) (by decide +kernel) 1 t
      change iterar 14 (9855+16384*t)=319697+531441*t at eq
      omega
  · rw [h] at hn
    rw [hn]
    apply par (l:=27883+34992*t) (r:=13055+16384*t) (i:=4) (j:=14)
        (a:=47055+59049*t) (by omega) (by omega)
    · have eq := afin (k:=16) (r:=52223) (s:=11) (x:=141164) (by decide +kernel) 1 t
      change iterar 16 (52223+65536*t)=141164+177147*t at eq
      omega
    · have eq := afin (k:=4) (r:=27883) (s:=3) (x:=47054) (by decide +kernel) 2187 t
      change iterar 4 (27883+34992*t)=47054+59049*t at eq
      omega
    · have eq := afin (k:=14) (r:=13055) (s:=12) (x:=423494) (by decide +kernel) 1 t
      change iterar 14 (13055+16384*t)=423494+531441*t at eq
      omega
  · rw [h] at hn
    rw [hn]
    apply par (l:=35521+39366*t) (r:=14783+16384*t) (i:=1) (j:=14)
        (a:=53283+59049*t) (by omega) (by omega)
    · have eq := afin (k:=16) (r:=59135) (s:=11) (x:=159848) (by decide +kernel) 1 t
      change iterar 16 (59135+65536*t)=159848+177147*t at eq
      omega
    · have eq := afin (k:=1) (r:=35521) (s:=1) (x:=53282) (by decide +kernel) 19683 t
      change iterar 1 (35521+39366*t)=53282+59049*t at eq
      omega
    · have eq := afin (k:=14) (r:=14783) (s:=12) (x:=479546) (by decide +kernel) 1 t
      change iterar 14 (14783+16384*t)=479546+531441*t at eq
      omega

def pendientes := listaAbiertas.filter fun r => !nueva r

theorem cuenta : pendientes.length=6800 := by decide +kernel

theorem salvo_pendientes (n : Nat) (hn : 2≤n) (hp : n%MF ∉ pendientes) :
    ∃ m, 1≤m ∧ m<n ∧ Identicos n m := by
  by_cases h : n%MF ∈ listaAbiertas
  · apply tres_filas
    have he : nueva (n%MF)=nueva n := by
      unfold nueva
      rw [Nat.mod_mod_of_dvd n (by decide : 65536 ∣ MF)]
    cases hv : nueva n with
    | true => rfl
    | false =>
      exfalso
      exact hp (List.mem_filter.mpr ⟨h,by simp [he,hv]⟩)
  · exact ley_salvo_abiertas n hn h

theorem reduccion :
    Collatz ↔ ∀ n, 2≤n → n%MF ∈ pendientes → ∃ m, 1≤m ∧ m<n ∧ Identicos n m := by
  rw [← ley_iff_collatz]
  constructor
  · exact fun h n hn _ => h n hn
  · intro h n hn
    by_cases hp : n%MF ∈ pendientes
    · exact h _ hn hp
    · exact salvo_pendientes _ hn hp

#print axioms adelante
#print axioms par
#print axioms tres_filas
#print axioms cuenta
#print axioms salvo_pendientes
#print axioms reduccion
end QuinceMenos
