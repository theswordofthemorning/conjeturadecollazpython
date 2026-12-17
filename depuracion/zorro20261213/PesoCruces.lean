/- Compatibilidad de los dos relojes en los cruces de bajadas. -/
import PesoFlechas
namespace PesoCruces
open VecinasPrefijo TerminalesHuella FechasTerminales InversaHuellas FuenteTerminal
open PesoFlechas
variable {U : Nat → Prop} {a b c i : Nat}

def Anteriores (U : Nat → Prop) (a : Nat) :=
  ∀ b, 0<b → b<a → Ruta a b → Reloj U b

theorem quieta (i : Nat) : I 1 i=(1,i) ∧ Z 1 i=(1,i) :=
  fin (by decide) (fun _ h => by unfold Baja at h; omega) i

theorem rd (u : Cubre U a) (ih : Anteriores U a) (r : a%3=2) (f : 3*b+1=2*a)
    (d : a%4=1) (h : 4*c=3*a+1) (i : Nat) :
    Avance U (Z b i) (Z a i) ∧ Avance U (I a i) (I c (i+1)) := by
  rw [ir r f,zd (by omega) d h]
  let n := a/24
  rcases (show a=24*n+5 ∨ a=24*n+17 by unfold n; omega) with l|l
  · have v : Baja b (b/2) := by
      rw [show b=16*n+3 by omega,show (16*n+3)/2=8*n+1 by omega]
      exact deTres n
    have y : Baja a b := Or.inr (Or.inr (Or.inl ⟨r,f⟩))
    have z : Baja a c := Or.inr (Or.inl ⟨by omega,d,h⟩)
    have av := (ih b (by omega) (by omega) (uno y)).2.2.2 (by omega) v
    have j := ih (c/2) (by omega) (by omega)
      (unir (uno z) (uno (Or.inl ⟨by omega,rfl⟩)))
    have t := j.2.1 (6*n+1) (by omega) (by omega)
    have ac : Avance U (I (b/2) (i+1)) (I (6*n+1) (i+1+1)) ∧
        Avance U (Z (b/2) (i+1)) (Z (6*n+1) (i+1+1)) := by
      by_cases k : n=0
      · rw [show b/2=1 by omega,show 6*n+1=1 by omega,
            (quieta (i+1)).1,(quieta (i+1)).2,(quieta (i+1+1)).1,(quieta (i+1+1)).2]
        exact ⟨.uno _,.uno _⟩
      have o := ih (b/2) (by omega) (by omega) (unir (uno y) (uno v))
      rw [zd (a:=b/2) (b:=6*n+1) (by omega) (by omega) (by omega)]
      exact ⟨(o.2.2.1 _ (by omega) (by omega) (by omega)).1 _,.cero⟩
    rw [zm (a:=b) (by omega) (by omega) v,zp (a:=c) (by omega) (by omega),
        ip (a:=c) (by omega) (by omega) (by omega),
        ir (a:=c/2) (b:=6*n+1) (by omega) (by omega)]
    exact ⟨.suma ac.2 (t.2 _),.suma (av.1 _) ac.1⟩
  have x : U (24*n+17) := u _ (by rw [l]; exact mismo _)
  have gc : 0<c := by omega
  have v := ih c gc (by omega) (uno (Or.inr (Or.inl ⟨by omega,d,h⟩)))
  have q : Fuente n (UltimaHoja.ultima b) := by
    unfold Fuente
    rw [show b=16*n+11 by omega]
    exact UltimaHoja.selector _ (by omega)
  have z : B b=0 := by
    rw [show b=16*n+11 by omega]
    exact soloR (by omega) (marca n) (by omega)
  have iz := (ih b (by omega) (by omega)
    (uno (Or.inr (Or.inr (Or.inl ⟨r,f⟩))))).1 i
  have arc : Avance U (Z b i) (I c (i+1)) := by
    unfold Z
    rw [z,Nat.add_zero,show c=18*n+13 by omega]
    exact .arco _ x q
  exact ⟨.suma arc (v.1 _),.suma iz arc⟩

theorem rp (ih : Anteriores U a) (r : a%3=2) (f : 3*b+1=2*a)
    (p : a%2=0) (i : Nat) :
    Avance U (Z b i) (Z a i) ∧ Avance U (I a i) (I (a/2) (i+1)) := by
  rw [ir r f,zp (by omega : 0<a) p]
  by_cases k : b=1
  · rw [k,show a/2=1 by omega,(quieta i).1,(quieta i).2,(quieta (i+1)).1,(quieta (i+1)).2]
    exact ⟨.uno _,.uno _⟩
  have m := ih b (by omega) (by omega) (uno (Or.inr (Or.inr (Or.inl ⟨r,f⟩))))
  rw [zd (a:=b) (b:=a/2) (by omega) (by omega) (by omega)]
  exact ⟨.cero,(m.2.2.1 _ (by omega) (by omega) (by omega)).1 _⟩

theorem rv (ih : Anteriores U a) (r : a%3=2) (f : 3*b+1=2*a)
    (d : a%4≠1) (p : a%2=1) (v : Baja a (a/2)) (i : Nat) :
    Avance U (Z b i) (Z a i) ∧ Avance U (I a i) (I (a/2) (i+1)) := by
  have w : ∃ F, FinImpar (2*(a/2)+1) F ∧ F%4=1 := by
    rw [show 2*(a/2)+1=a by omega]
    rcases v with m|m|m|m
    · omega
    · omega
    · omega
    exact m.2.2.2
  obtain ⟨F,g,m⟩ := mitad.mp w
  have x := (mixto (a:=b) (by omega) g m).1
  have t := ih b (by omega) (by omega) (uno (Or.inr (Or.inr (Or.inl ⟨r,f⟩))))
  have j := ih (a/2) (by omega) (by omega) (uno v)
  rw [ir r f,ir (a:=a/2) (b:=b/2) (by omega) (by omega),
      zm (a:=a) (by omega) d v,zm (a:=b) (by omega) (by omega) x]
  exact ⟨(j.2.1 _ (by omega) (by omega)).2 _,(t.2.2.2 (by omega) x).1 _⟩

theorem dv (ih : Anteriores U a) (d : a%4=1) (k : 1<a) (v : Baja a (a/2)) :
    Encierra U a (a/2) 1 := by
  obtain ⟨F,g,m⟩ : ∃ F, FinImpar a F ∧ F%4=1 := by
    rcases v with h|h|h|h
    · omega
    · omega
    · omega
    exact h.2.2.2
  have z : FinImpar a (3*(a/2+1)) := ⟨1,a/2+1,by omega,by omega,rfl⟩
  have := TerminalesHuella.unico z g
  let b := (3*a+1)/4
  have o : 4*b=3*a+1 := by unfold b; omega
  have y : Baja a b := Or.inr (Or.inl ⟨k,d,o⟩)
  have t := ih (b/2) (by omega) (by omega)
    (unir (uno y) (uno (Or.inl ⟨by omega,rfl⟩)))
  constructor
  · intro l
    by_cases r : a%3=2
    · let c := (2*a-1)/3
      have f : 3*c+1=2*a := by unfold c; omega
      rw [ir r f,ir (a:=a/2) (b:=c/2) (by omega) (by omega)]
      have s := ih c (by omega) (by omega) (uno (Or.inr (Or.inr (Or.inl ⟨r,f⟩))))
      have w : FinImpar (2*(a/2)+1) F := by rw [show 2*(a/2)+1=a by omega]; exact g
      obtain ⟨G,e,h⟩ := (mitad (b:=a/2)).mp ⟨F,w,m⟩
      have x := (mixto (a:=c) (c:=a/2) (by omega) e h).1
      exact (s.2.2.2 (by omega) x).1 _
    rw [idoble k r d o,ip (a:=b) (by omega) (by omega) (by omega),
        ir (a:=b/2) (b:=a/2/2) (by omega) (by omega),
        ip (a:=a/2) (by omega) (by omega) (by omega)]
    exact .cero
  intro l
  rw [zd k d o,zp (a:=b) (by omega) (by omega),zp (a:=a/2) (by omega) (by omega)]
  exact (t.2.1 _ (by omega) (by omega)).2 _

end PesoCruces
#print axioms PesoCruces.rd
#print axioms PesoCruces.rp
#print axioms PesoCruces.rv
#print axioms PesoCruces.dv
