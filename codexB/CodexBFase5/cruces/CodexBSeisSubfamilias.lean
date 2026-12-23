import CodexBBrazosAfines

/- Codex B · Seis subfamilias de seis padres. Se certifican las
   cinco uniones, con el mismo parámetro libre de principio a fin. -/
namespace CodexBSeisSubfamilias
open CodexBBrazosAfines CodexBUnionDeV CodexBPrimeraV IgualdadIdentitaria
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def sub (r s k h : ℕ) : Linea := ⟨r+589824*s,589824*(2^k*3^h)⟩
theorem parametro (r s k h t : ℕ) :
    num (sub r s k h) t=r+589824*(s+2^k*3^h*t) := by
  simp only [num,sub]
  ring

def A := sub 94959 0 49 0
def B := sub 192511 0 31 12
def C := sub 180223 1 33 12
def D := sub 360447 2 34 12
def E := sub 378651 4 38 10
def F := sub 453871 4 0 34

def U : Linea := ⟨37466590,131006767241916063940608⟩
def V : Linea := ⟨337199314,1179060905177244575465472⟩
def W : Linea := ⟨120028468,419695019469829734137856⟩
def Y : Linea := ⟨33758008,118039224225889612726272⟩
def Z : Linea := ⟨8439502,589824*3^35⟩

def par (v : Linea) : Linea := ⟨2*v.c,2*v.m⟩
def imp (v : Linea) : Linea := ⟨(v.c-1)/3,v.m/3⟩

def Lazo (x y v : Linea) (a b t : ℕ) :=
  Junta (num x t) (num y t) (num v t) ∧
    Unico (num x t) (num y t) a b ∧
    camino a (num x t)=num v t ∧ camino b (num y t)=num v t

theorem verifica {x y v : Linea} {a b : ℕ}
    (g : prueba v (par v) a x=true) (h : prueba v (imp v) b y=true)
    (s : v.c%6=4 ∧ v.m%6=0) (t : ℕ) : Lazo x y v (a+1) (b+1) t := by
  have p : Menor (imp v) (par v) := by unfold Menor imp par;simp only;omega
  have e := CodexBBrazosAfines.une g h (.inr p) s t
  exact ⟨e.1,e.2,extremo (brazo g t),extremo (brazo h t)⟩

theorem ab (t : ℕ) : Lazo A B U 56 26 t :=
  verifica (a:=55) (b:=25) (by decide +kernel) (by decide +kernel) (by decide) t

theorem dc (t : ℕ) : Lazo D C V 31 30 t :=
  verifica (a:=30) (b:=29) (by decide +kernel) (by decide +kernel) (by decide) t

theorem ve (t : ℕ) : Lazo V E W 17 54 t :=
  verifica (a:=16) (b:=53) (by decide +kernel) (by decide +kernel) (by decide) t

theorem uw (t : ℕ) : Lazo U W Y 26 7 t :=
  verifica (a:=25) (b:=6) (by decide +kernel) (by decide +kernel) (by decide) t

theorem yf (t : ℕ) : Lazo Y F Z 2 1 t :=
  verifica (a:=1) (b:=0) (by decide +kernel) (by decide +kernel) (by decide) t

theorem seis (t : ℕ) : Grupo [num A t,num B t,num C t,num D t,num E t,num F t] (num Z t) := by
  have u := (ab t).1.par
  have v := CodexBOrdenDeUnion.permuta (dc t).1.par (List.Perm.swap _ _ [])
  have agrega {S : List ℕ} {x y z : ℕ} (g : Grupo S x) (h : Junta x y z) :
      Grupo (S++[y]) z := by
    refine ⟨h.1,fun j=>?_⟩
    rw [h.2,g.2]
    simp
    exact ⟨fun r i b=>b.elim (r.1 i) (fun e=>e.symm ▸ r.2),fun r=>
      ⟨fun _ b=>r _ (.inl b),r y (.inr rfl)⟩⟩
  have a := agrega v (ve t).1
  exact agrega (CodexBUnionDeV.une u a (uw t).1) (yf t).1

theorem orden (t : ℕ) : num A t<num B t ∧ num B t<num C t ∧ num C t<num D t ∧
    num D t<num E t ∧ num E t<num F t :=
  ⟨menor (by decide +kernel) t,menor (by decide +kernel) t,menor (by decide +kernel) t,
    menor (by decide +kernel) t,menor (by decide +kernel) t⟩

theorem final (t : ℕ) : num Z t=3*num F t+1 := by
  rw [F,parametro,num,Z]
  ring

end CodexBSeisSubfamilias
#print axioms CodexBSeisSubfamilias.parametro
#print axioms CodexBSeisSubfamilias.ab
#print axioms CodexBSeisSubfamilias.dc
#print axioms CodexBSeisSubfamilias.ve
#print axioms CodexBSeisSubfamilias.uw
#print axioms CodexBSeisSubfamilias.yf
#print axioms CodexBSeisSubfamilias.seis
#print axioms CodexBSeisSubfamilias.orden
#print axioms CodexBSeisSubfamilias.final
